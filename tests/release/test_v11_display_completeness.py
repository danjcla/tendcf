"""Hermetic pure-stdlib tests (`python3 -I -S -W error`) for #204 (plan N6 / E10): one canonical display-completeness verdict.

The trusted briefing renderer and the device validator share ONE typed verdict (`v11_contract.DisplayCompleteness`).
These tests pin every display budget boundary (32 hunks / 33 hunks; 64 initial entries; 32 coverage lines; 64 re-adoption
entries and the 512-character value bound; 200 diff lines; 16 KiB per file; 128 KiB total; binary / oversized / digest-only
content), the strict wire form of the verdict, the device-pinned `require_complete_display` refusal at BOTH boundaries
(propose / preview before any nonce exists, and accept on the device, recomputed from the verified release and the device's
own baseline), and the adversarial case of a validly signed approval whose `briefing_sha256` matches an abbreviated
briefing.

Fixtures (TUF keyring, v11 goal/release builders, `_Device`, signer) are reused from `test_v11_device_stage4.py` and
`test_v11_u1_doctor_and_gates.py`.
"""

from __future__ import annotations

import copy
import importlib.util
import io
import json
import os
import shutil
import sys
import tarfile
import types
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

REPO = Path(__file__).resolve().parents[2]


def _load(name: str, path: Path) -> Any:
    existing = sys.modules.get(name)
    if existing is not None:
        return existing
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


_U = _load("_dc204_u1_gates_mod", REPO / "tests" / "release" / "test_v11_u1_doctor_and_gates.py")
_H = _U._H
_DV = _U._DV
_V11S4 = _U._V11S4
_AE = _U._AE
NOW = _U.NOW
HOST_KEY = _U.HOST_KEY
CUR_USER = _U.CUR_USER
CUR_GROUP = _U.CUR_GROUP
_env = _U._env
_tmp_root = _U._tmp_root
_per_change_record = _U._per_change_record
_Device = _U._Device
_V11C = _V11S4._V11C  # the module the stage-4 renderer builds its verdict with
_DC = _V11C.DisplayCompleteness


def _contract() -> Any:
    """The v11 contract module instance the validator itself uses (isinstance checks need this exact instance)."""
    return _DV._get_v11_contract()


def _sha(raw: bytes) -> str:
    return _H._sha256_pref(raw)


def _core_snapshot(state: Path) -> dict[str, tuple[Any, ...]]:
    """Snapshot of the authority-bearing state: approval store (nonces / replay), HWM, current pointer, generations.

    A refused propose may stage verified content under quarantine and a refused accept records a rejection under
    `rejects/`; neither may touch the approval store, the high-water mark or the active generation.
    """
    keep = ("approval", "hwm.json", "current", "gen")
    return {k: v for k, v in _U._snapshot(state).items() if k.split("/", 1)[0] in keep}


# ---------------------------------------------------------------------------
# 1. The canonical verdict type
# ---------------------------------------------------------------------------


class TestDisplayCompletenessType(unittest.TestCase):
    def test_empty_is_complete_and_canonical_doc_roundtrips(self) -> None:
        dc = _DC.of(())
        self.assertTrue(dc.complete)
        self.assertFalse(dc.truncated)
        self.assertEqual(dc.to_doc(), {"complete": True, "reasons": []})
        self.assertEqual(_DC.from_doc(dc.to_doc()), dc)

    def test_of_aggregates_sorts_and_merges(self) -> None:
        a = _DC.of([("entry_cap_exceeded", "hunks", 2), ("diff_lines_cap", "file", 1), ("entry_cap_exceeded", "hunks", 3)])
        self.assertFalse(a.complete)
        self.assertEqual(
            a.to_doc()["reasons"],
            [
                {"code": "diff_lines_cap", "count": 1, "scope": "file"},
                {"code": "entry_cap_exceeded", "count": 5, "scope": "hunks"},
            ],
        )
        b = _DC.of([("content_binary", "tree", 4)])
        m = a.merged(b)
        self.assertEqual(m.reason_codes(), ("tree:content_binary", "file:diff_lines_cap", "hunks:entry_cap_exceeded"))
        # merging is order independent (canonical form)
        self.assertEqual(m, b.merged(a))
        self.assertEqual(_DC.from_doc(m.to_doc()), m)

    def test_truncated_flag_is_a_pure_function_of_the_gap_classes(self) -> None:
        for code in _V11C.DISPLAY_GAP_TRUNCATION_CODES:
            self.assertTrue(_DC.of([(code, "file", 1)]).truncated, code)
        for code in (
            _V11C.GAP_CONTENT_BINARY,
            _V11C.GAP_CONTENT_OVERSIZED,
            _V11C.GAP_CONTENT_DIGEST_ONLY,
            _V11C.GAP_ENTRY_NON_RENDERABLE,
        ):
            dc = _DC.of([(code, "file", 1)])
            self.assertFalse(dc.truncated, code)
            self.assertFalse(dc.complete, code)  # non-renderable still makes the display incomplete
        self.assertTrue(_V11C.DISPLAY_GAP_TRUNCATION_CODES < _V11C.DISPLAY_GAP_CODES)

    def test_every_documented_code_and_scope_constructs(self) -> None:
        for code in sorted(_V11C.DISPLAY_GAP_CODES):
            for scope in sorted(_V11C.DISPLAY_GAP_SCOPES):
                self.assertFalse(_DC.of([(code, scope, 1)]).complete)

    def test_malformed_gaps_and_documents_fail_closed(self) -> None:
        for bad in (
            ("nope", "file", 1),
            ("diff_lines_cap", "nope", 1),
            ("diff_lines_cap", "file", 0),
            ("diff_lines_cap", "file", -1),
            ("diff_lines_cap", "file", True),
            ("diff_lines_cap", "file", 1.0),
            ("diff_lines_cap", "file", "1"),
            ("diff_lines_cap", "file", 2**31 + 1),
        ):
            with self.assertRaises(_V11C.DisplayCompletenessError, msg=repr(bad)):
                _DC.of([bad])
        good = _DC.of([("diff_bytes_cap", "file", 2)]).to_doc()
        for mutate in (
            lambda d: d.update(complete=True),  # contradicts the reasons
            lambda d: d.update(complete=1),  # not a JSON boolean
            lambda d: d.update(extra=1),
            lambda d: d.pop("complete"),
            lambda d: d.update(reasons="x"),
            lambda d: d["reasons"][0].update(extra=1),
            lambda d: d["reasons"][0].update(code="unknown"),
            lambda d: d["reasons"][0].update(count=True),
            lambda d: d["reasons"].append(copy.deepcopy(d["reasons"][0])),  # duplicate (code, scope)
        ):
            doc = copy.deepcopy(good)
            mutate(doc)
            with self.assertRaises(_V11C.DisplayCompletenessError, msg=repr(doc)):
                _DC.from_doc(doc)
        with self.assertRaises(_V11C.DisplayCompletenessError):
            _DC.from_doc(None)
        # an empty reasons list may never be flagged incomplete
        with self.assertRaises(_V11C.DisplayCompletenessError):
            _DC.from_doc({"complete": False, "reasons": []})
        # non-canonical (unsorted) construction is refused rather than silently reordered
        with self.assertRaises(_V11C.DisplayCompletenessError):
            _DC((_V11C.DisplayGap("entry_cap_exceeded", "hunks", 1), _V11C.DisplayGap("diff_lines_cap", "file", 1)))


# ---------------------------------------------------------------------------
# 2. Bounded unified diff: every cap names its typed gap (200 lines / 16 KiB / 128 KiB / binary / oversized)
# ---------------------------------------------------------------------------


def _lines(n: int, width: int = 1) -> bytes:
    return b"".join(b"x" * width + b"\n" for _ in range(n))


class TestBoundedDiffGapCodes(unittest.TestCase):
    ex = staticmethod(_V11S4._format_unified_diff_bounded_ex)

    def test_200_line_boundary(self) -> None:
        # unified diff of b"" -> N added lines is `---`, `+++`, one `@@` header and N `+` lines: N + 3 lines in total.
        text, used, gap = self.ex(b"", _lines(197), label="f.txt", budget_remaining=1 << 20)
        self.assertIsNone(gap)
        self.assertEqual(len(text.split("\n")), 200)
        self.assertNotIn("<diff truncated>", text)
        text2, _used2, gap2 = self.ex(b"", _lines(198), label="f.txt", budget_remaining=1 << 20)
        self.assertEqual(gap2, _V11C.GAP_DIFF_LINES_CAP)
        self.assertIn("<diff truncated>", text2)

    def test_per_file_16_kib_boundary(self) -> None:
        cap = _V11S4.MAX_DIFF_BYTES_PER_FILE
        self.assertEqual(cap, 16 * 1024)
        # One long added line: output size is linear in its width, so find the exact fitting width.
        lo, hi = 1, cap
        while lo < hi:
            mid = (lo + hi + 1) // 2
            _t, _u, g = self.ex(b"", b"y" * mid + b"\n", label="f.txt", budget_remaining=1 << 20)
            if g is None:
                lo = mid
            else:
                hi = mid - 1
        _t, used, gap = self.ex(b"", b"y" * lo + b"\n", label="f.txt", budget_remaining=1 << 20)
        self.assertIsNone(gap)
        self.assertEqual(used, cap)  # fills the cap exactly, one byte more truncates
        _t2, _u2, gap2 = self.ex(b"", b"y" * (lo + 1) + b"\n", label="f.txt", budget_remaining=1 << 20)
        self.assertEqual(gap2, _V11C.GAP_DIFF_BYTES_CAP)

    def test_total_budget_exhaustion_is_a_distinct_gap_for_truncation_and_omission(self) -> None:
        big = b"".join(b"line %04d\n" % i for i in range(150))
        text, _u, gap = self.ex(b"", big, label="f.txt", budget_remaining=300)  # smaller than the 16 KiB per-file cap
        self.assertEqual(gap, _V11C.GAP_DIFF_BUDGET_EXHAUSTED)
        self.assertTrue(text)
        self.assertEqual(self.ex(b"", big, label="f.txt", budget_remaining=0), ("", 0, _V11C.GAP_DIFF_BUDGET_EXHAUSTED))
        # budget exactly equal to the per-file cap: the per-file cap is the binding limit
        _t, _u, gap_eq = self.ex(b"", b"y" * 20000 + b"\n", label="f.txt", budget_remaining=_V11S4.MAX_DIFF_BYTES_PER_FILE)
        self.assertEqual(gap_eq, _V11C.GAP_DIFF_BYTES_CAP)

    def test_non_renderable_inputs_are_typed(self) -> None:
        # binary (not UTF-8): digest only
        text, _u, gap = self.ex(b"a\n", b"\xff\xfe\x00bin", label="b.bin", budget_remaining=4096)
        self.assertEqual(gap, _V11C.GAP_CONTENT_BINARY)
        self.assertTrue(text.startswith("binary b.bin:"))
        # oversized (> MAX_DIFF_INPUT_BYTES): digest only
        text2, _u2, gap2 = self.ex(b"a\n", b"z" * (_V11S4.MAX_DIFF_INPUT_BYTES + 1), label="big.txt", budget_remaining=4096)
        self.assertEqual(gap2, _V11C.GAP_CONTENT_OVERSIZED)
        self.assertTrue(text2.startswith("large-file big.txt:"))
        # ... and exactly at the bound is still diffed as text
        _t3, _u3, gap3 = self.ex(b"", b"z" * (_V11S4.MAX_DIFF_INPUT_BYTES), label="edge.txt", budget_remaining=1 << 20)
        self.assertNotEqual(gap3, _V11C.GAP_CONTENT_OVERSIZED)
        # a digest-only message that does not fit the remaining budget is an omission, not a silent drop
        self.assertEqual(
            self.ex(b"a\n", b"\xff\xfe\x00bin", label="b.bin", budget_remaining=10),
            ("", 0, _V11C.GAP_DIFF_BUDGET_EXHAUSTED),
        )

    def test_identical_inputs_have_no_gap_and_legacy_view_is_unchanged(self) -> None:
        self.assertEqual(self.ex(b"same\n", b"same\n", label="f", budget_remaining=100), ("", 0, None))
        legacy = _V11S4._format_unified_diff_bounded
        self.assertEqual(legacy(b"a\n", b"\xff\xfe\x00bin", label="b.bin", budget_remaining=4096)[2], False)
        self.assertEqual(legacy(b"", _lines(198), label="f.txt", budget_remaining=1 << 20)[2], True)
        self.assertEqual(legacy(b"", _lines(5), label="f.txt", budget_remaining=0), ("", 0, True))


# ---------------------------------------------------------------------------
# 3. Stage-4 annotations carry the verdict (files, trees, merged extra gaps)
# ---------------------------------------------------------------------------


class TestStage4AnnotationVerdict(unittest.TestCase):
    def setUp(self) -> None:
        td, self.root = _tmp_root()
        self.addCleanup(td.cleanup)
        self.state = self.root / "state"
        self.state.mkdir(mode=0o700)
        (self.state / "blobs").mkdir(mode=0o700)
        (self.state / "trees").mkdir(mode=0o700)
        self.home = self.root / "home"
        self.home.mkdir()
        self.pol = _H._build_tar({"promises.cf": (0o644, b"# ok\n")}, prefix="policy/")

    def _file_entry(self, raw: bytes) -> dict[str, Any]:
        sha = _sha(raw)
        (self.state / "blobs" / f"sha256-{sha.split(':', 1)[1]}").write_bytes(raw)
        return {
            "state": "present",
            "bundle": "dotfiles",
            "owner": CUR_USER,
            "group": CUR_GROUP,
            "mode": "0644",
            "conflict_policy": "refuse",
            "content": {"blob": {"sha256": sha, "size_bytes": len(raw)}},
        }

    def _render(self, files: dict[str, bytes] | None = None, trees: dict[str, bytes] | None = None, **kw: Any) -> Any:
        fentries = {os.fspath(self.home / name): self._file_entry(raw) for name, raw in (files or {}).items()}
        tentries: dict[str, Any] = {}
        for tid, tar in (trees or {}).items():
            tsha = _sha(tar)
            (self.state / "trees" / f"sha256-{tsha.split(':', 1)[1]}.tar").write_bytes(tar)
            tentries[tid] = {"state": "present", "sha256": tsha, "file_count": 1, "total_bytes": len(tar)}
        goal = _H._build_v11_goal(policy_tar_bytes=self.pol, files=fentries or None, trees=tentries or None)
        return _V11S4.render_v11_briefing_annotations(
            self.state, baseline_goal=None, proposed_goal=goal, diff=None, ledger_rows=[], **kw
        )

    def test_small_text_change_is_complete(self) -> None:
        ann, summary = self._render(files={"a.txt": b"hello\n"})
        self.assertEqual(ann["display_completeness"], {"complete": True, "reasons": []})
        self.assertFalse(ann["briefing_truncated"])
        self.assertFalse(any("briefing-incomplete" in ln for ln in summary), summary)

    def test_file_diff_lines_cap_boundary(self) -> None:
        ann_ok, _ = self._render(files={"ok.txt": _lines(197)})
        self.assertTrue(_DC.from_doc(ann_ok["display_completeness"]).complete, ann_ok["display_completeness"])
        ann_cut, summary = self._render(files={"cut.txt": _lines(198)})
        dc = _DC.from_doc(ann_cut["display_completeness"])
        self.assertEqual(dc.reason_codes(), ("file:diff_lines_cap",))
        self.assertTrue(ann_cut["briefing_truncated"])
        self.assertEqual(ann_cut["briefing_truncated"], dc.truncated)  # derived from the one object
        self.assertTrue(any("briefing-incomplete" in ln and "file:diff_lines_cap" in ln for ln in summary), summary)

    def test_file_diff_bytes_cap(self) -> None:
        ann, _ = self._render(files={"wide.txt": b"y" * 20000 + b"\n"})
        self.assertEqual(_DC.from_doc(ann["display_completeness"]).reason_codes(), ("file:diff_bytes_cap",))

    def test_binary_and_oversized_files_are_incomplete(self) -> None:
        ann_b, _ = self._render(files={"bin.dat": b"\xff\xfe\x00\x01 binary"})
        dc_b = _DC.from_doc(ann_b["display_completeness"])
        self.assertEqual(dc_b.reason_codes(), ("file:content_binary",))
        self.assertFalse(ann_b["briefing_truncated"])  # not a budget truncation, but still incomplete
        ann_o, _ = self._render(files={"huge.txt": b"z" * (_V11S4.MAX_DIFF_INPUT_BYTES + 1)})
        self.assertEqual(_DC.from_doc(ann_o["display_completeness"]).reason_codes(), ("file:content_oversized",))

    def test_128_kib_total_budget_boundary_with_real_constants(self) -> None:
        self.assertEqual(_V11S4.MAX_BRIEFING_TOTAL_DIFF_BYTES, 128 * 1024)
        # 190 lines of 100 bytes: the 16 KiB per-file byte cap binds before the 200-line cap. Each diff uses at most
        # 16 KiB, so while at least 16 KiB of the shared 128 KiB budget remain the per-file cap is the binding limit (the
        # first eight files); the ninth is cut by what is left of the shared budget, and later ones by an empty budget.
        def body(i: int) -> bytes:
            return b"".join(b"%03d %s\n" % (i * 1000 + j, b"y" * 94) for j in range(190))

        def reasons(n: int) -> tuple[dict[str, int], Any]:
            ann, _ = self._render(files={f"w{i}.txt": body(i) for i in range(n)})
            doc = _DC.from_doc(ann["display_completeness"]).to_doc()["reasons"]
            return {r["code"]: r["count"] for r in doc}, ann

        r8, _ = reasons(8)
        self.assertEqual(r8, {"diff_bytes_cap": 8})
        r9, ann9 = reasons(9)
        self.assertEqual(r9, {"diff_bytes_cap": 8, "diff_budget_exhausted": 1})
        self.assertEqual(ann9["file_diff_stats"]["omitted"], 0)  # truncated, not omitted
        self.assertTrue(ann9["briefing_truncated"])
        r10, ann10 = reasons(10)
        self.assertEqual(r10["diff_bytes_cap"], 8)
        self.assertEqual(r10["diff_budget_exhausted"], 2)
        self.assertEqual(sum(r10.values()), 10)  # every changed file is accounted for, none silently dropped
        self.assertEqual(ann10["file_diff_stats"]["total_changed"], 10)

    def test_file_omitted_entirely_by_an_exhausted_budget_is_a_gap(self) -> None:
        files = {f"m{i}.txt": b"".join(b"line %03d of file %d\n" % (j, i) for j in range(40)) for i in range(4)}
        with mock.patch.object(_V11S4, "MAX_BRIEFING_TOTAL_DIFF_BYTES", 400):
            ann, _ = self._render(files=files)
        stats = ann["file_diff_stats"]
        self.assertEqual(stats["total_changed"], 4)
        self.assertGreater(stats["omitted"], 0)  # whole files are left out of the display ...
        dc = _DC.from_doc(ann["display_completeness"])
        file_gaps = sum(g["count"] for g in dc.to_doc()["reasons"] if g["scope"] == "file")
        self.assertEqual(file_gaps, stats["omitted"] + stats["partial_truncated"])  # ... and each one is accounted for
        self.assertIn("file:diff_budget_exhausted", dc.reason_codes())

    def test_tree_dir_and_mode_change_messages_omitted_by_budget_are_gaps(self) -> None:
        t_old = _H._build_tar({"bin/tool.sh": (0o645, b"#!/bin/sh\necho hi\n")})
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
            ti_f = tarfile.TarInfo(name="bin/tool.sh")
            ti_f.mode = 0o745  # content-identical, normalized mode 0444 -> 0555
            ti_f.size = len(b"#!/bin/sh\necho hi\n")
            tf.addfile(ti_f, io.BytesIO(b"#!/bin/sh\necho hi\n"))
            ti_d = tarfile.TarInfo(name="empty-dir/")
            ti_d.type = tarfile.DIRTYPE
            ti_d.mode = 0o755
            tf.addfile(ti_d)
        t_new = buf.getvalue()
        entries = {}
        for tid, tar in (("old", t_old), ("new", t_new)):
            tsha = _sha(tar)
            (self.state / "trees" / f"sha256-{tsha.split(':', 1)[1]}.tar").write_bytes(tar)
            entries[tid] = {"state": "present", "sha256": tsha, "file_count": 1, "total_bytes": len(tar)}
        g_old = _H._build_v11_goal(policy_tar_bytes=self.pol, trees={"sk": entries["old"]})
        g_new = _H._build_v11_goal(policy_tar_bytes=self.pol, trees={"sk": entries["new"]})
        diff = {"hunks": {"dotfiles": {"artifact-tree": {"sk": {"old": entries["old"], "new": entries["new"]}}}}}
        ann, _ = _V11S4.render_v11_briefing_annotations(
            self.state, baseline_goal=g_old, proposed_goal=g_new, diff=diff, ledger_rows=[]
        )
        self.assertTrue(_DC.from_doc(ann["display_completeness"]).complete)  # both changes shown with the full budget
        with mock.patch.object(_V11S4, "MAX_BRIEFING_TOTAL_DIFF_BYTES", 8):
            ann2, _ = _V11S4.render_v11_briefing_annotations(
                self.state, baseline_goal=g_old, proposed_goal=g_new, diff=diff, ledger_rows=[]
            )
        stats = ann2["tree_diff_stats"]["dotfiles/sk"]
        self.assertEqual((stats["total_changed"], stats["displayed"], stats["omitted"]), (2, 0, 2))
        self.assertEqual(
            _DC.from_doc(ann2["display_completeness"]).to_doc()["reasons"],
            [{"code": "diff_budget_exhausted", "count": 2, "scope": "tree"}],
        )

    def test_tree_budget_omission_oversized_member_and_clean_tree(self) -> None:
        clean = _H._build_tar({"a.txt": (0o644, b"ok\n")})
        ann_c, _ = self._render(trees={"sk": clean})
        self.assertTrue(_DC.from_doc(ann_c["display_completeness"]).complete)
        big = _H._build_tar({f"f{i:02d}.txt": (0o644, (f"val-{i}\n" * 20).encode()) for i in range(6)})
        with mock.patch.object(_V11S4, "MAX_BRIEFING_TOTAL_DIFF_BYTES", 250):
            ann_t, _ = self._render(trees={"sk2": big})
        dc_t = _DC.from_doc(ann_t["display_completeness"])
        self.assertIn("tree:diff_budget_exhausted", dc_t.reason_codes())
        tstats = ann_t["tree_diff_stats"]["dotfiles/sk2"]
        self.assertTrue(tstats["truncated"])
        self.assertGreater(tstats["omitted"], 0)  # at least one member is left out entirely ...
        tree_gaps = sum(g["count"] for g in dc_t.to_doc()["reasons"] if g["scope"] == "tree")
        # ... and every omitted or partially shown member is accounted for in the verdict
        self.assertEqual(tree_gaps, tstats["omitted"] + tstats["partial_truncated"])
        huge = _H._build_tar({"huge.bin": (0o644, b"q" * (_V11S4.MAX_DIFF_INPUT_BYTES + 1))})
        ann_h, _ = self._render(trees={"sk3": huge})
        self.assertEqual(_DC.from_doc(ann_h["display_completeness"]).reason_codes(), ("tree:content_oversized",))

    def test_extra_renderer_gaps_merge_into_the_single_verdict(self) -> None:
        ann, summary = self._render(
            files={"a.txt": b"hello\n"},
            extra_display_gaps=(("entry_cap_exceeded", "hunks", 1), ("readoption_omitted", "readoption", 3)),
        )
        dc = _DC.from_doc(ann["display_completeness"])
        self.assertEqual(dc.reason_codes(), ("hunks:entry_cap_exceeded", "readoption:readoption_omitted"))
        self.assertTrue(ann["briefing_truncated"])
        self.assertTrue(any("briefing-incomplete" in ln for ln in summary), summary)


# ---------------------------------------------------------------------------
# 4. Renderer budgets (hunk cap, coverage, initial entries, re-adoption) via the real renderer on a minimal release
# ---------------------------------------------------------------------------


def _goal_v10(
    *, domains: dict[str, Any] | None = None, extra_top: dict[str, Any] | None = None, schema_version: int = 10
) -> dict[str, Any]:
    doms: dict[str, Any] = {
        "device-trust": {
            "coverage": "comprehensive",
            "entries": {"trust-policy": {"consent": {"local_yes_required": True, "state": "present", "tier": "consented"}}},
        }
    }
    doms.update(domains or {})
    g: dict[str, Any] = {"schema_version": schema_version, "host": HOST_KEY, "domains": doms}
    g.update(extra_top or {})
    return g


def _stub_vc(goal: dict[str, Any], *, pinned: bool = True) -> Any:
    cfg = types.SimpleNamespace(host_id="mac-dc204", host_key=HOST_KEY, require_complete_display=pinned)
    return types.SimpleNamespace(
        cfg=cfg,
        goal_doc=goal,
        prev_hwm=None,
        rel_ver=2,
        tgt_sha="a" * 64,
        policy_sha="sha256:" + "b" * 64,
        proj_sha="sha256:" + "c" * 64,
        state_dir=None,
        v11_quarantined=None,
    )


def _render_ex(vc: Any, *, baseline: dict[str, Any] | None, diff: dict[str, Any] | None, **kw: Any) -> Any:
    return _DV._render_change_briefing_ex(vc, baseline_goal=baseline, diff=diff, ceremony_class="ordinary", **kw)


def _hunk_diff(n: int) -> dict[str, Any]:
    return {
        "hunks": {"dotfiles": {"file": {f"/h/f{i:03d}": {"old": {"state": "absent"}, "new": {"state": "absent"}} for i in range(n)}}}
    }


class TestRendererBudgets(unittest.TestCase):
    def _verdict(self, n: int | dict[str, Any], baseline_goal: Any = None) -> tuple[Any, list[str]]:
        diff = _hunk_diff(n) if isinstance(n, int) else n
        goal = _goal_v10()
        base = goal if baseline_goal is None else baseline_goal
        doc, sha, dc = _render_ex(_stub_vc(goal), baseline=base, diff=diff)
        self.assertTrue(sha.startswith("sha256:"))
        return dc, doc["summary"]

    def test_hunk_cap_32_accepted_33_refused(self) -> None:
        self.assertEqual(_DV.BRIEFING_MAX_HUNK_LINES, 32)  # the cap is kept
        dc32, summary32 = self._verdict(32)
        self.assertTrue(dc32.complete, dc32.reason_codes())
        self.assertFalse(any("more hunk(s)" in ln for ln in summary32))
        dc33, summary33 = self._verdict(33)
        self.assertEqual(dc33.to_doc()["reasons"], [{"code": "entry_cap_exceeded", "count": 1, "scope": "hunks"}])
        self.assertTrue(any("1 more hunk(s)" in ln for ln in summary33), summary33)
        dc40, _ = self._verdict(40)
        self.assertEqual(dc40.to_doc()["reasons"], [{"code": "entry_cap_exceeded", "count": 8, "scope": "hunks"}])

    def test_unparseable_hunk_structure_is_non_renderable(self) -> None:
        for diff in (
            {"hunks": "oops"},
            {"hunks": {"dotfiles": "oops"}},
            {"hunks": {"dotfiles": {"file": "oops"}}},
        ):
            dc, _ = self._verdict(diff)
            self.assertEqual(dc.reason_codes(), ("hunks:entry_non_renderable",), diff)

    def test_coverage_changes_are_listed_and_capped_at_32(self) -> None:
        def cov(n: int) -> dict[str, Any]:
            return {"coverage_changes": {f"dom{i:03d}": {"old": "not-yet-migrated", "new": "comprehensive"} for i in range(n)}}

        dc1, summary1 = self._verdict(cov(1))
        self.assertTrue(dc1.complete)
        self.assertIn("  - [coverage] dom000: not-yet-migrated -> comprehensive", summary1)
        dc32, _ = self._verdict(cov(32))
        self.assertTrue(dc32.complete)
        dc33, summary33 = self._verdict(cov(33))
        self.assertEqual(dc33.to_doc()["reasons"], [{"code": "entry_cap_exceeded", "count": 1, "scope": "coverage"}])
        self.assertTrue(any("1 more coverage change(s)" in ln for ln in summary33), summary33)
        bad, _ = self._verdict({"coverage_changes": {"d": {"old": "x"}}})
        self.assertEqual(bad.reason_codes(), ("coverage:entry_non_renderable",))
        bad2, _ = self._verdict({"coverage_changes": ["x"]})
        self.assertEqual(bad2.reason_codes(), ("coverage:entry_non_renderable",))

    def test_hunks_and_coverage_gaps_combine_in_one_verdict(self) -> None:
        diff = _hunk_diff(33)
        diff["coverage_changes"] = {f"dom{i:03d}": {"old": "a", "new": "b"} for i in range(33)}
        dc, _ = self._verdict(diff)
        self.assertEqual(dc.reason_codes(), ("coverage:entry_cap_exceeded", "hunks:entry_cap_exceeded"))

    def _first_adoption(self, n_entries: int) -> Any:
        files = {f"/h/f{i:03d}": {"state": "absent"} for i in range(n_entries)}
        goal = _goal_v10(domains={"dotfiles": {"coverage": "comprehensive", "entries": {"file": files}}})
        return _render_ex(_stub_vc(goal), baseline=None, diff=None)

    def test_initial_adoption_entry_cap_64(self) -> None:
        self.assertEqual(_DV.BRIEFING_MAX_INITIAL_ENTRY_LINES, 64)
        # the `device-trust` trust-policy entry also counts as one initial entry line
        _doc, _sha, dc63 = self._first_adoption(63)
        self.assertTrue(dc63.complete, dc63.reason_codes())
        _doc, _sha, dc64 = self._first_adoption(64)
        self.assertEqual(dc64.to_doc()["reasons"], [{"code": "entry_cap_exceeded", "count": 1, "scope": "initial"}])

    def _readoption(self, n_changed: int, *, value: Any = "v") -> Any:
        old = _goal_v10(
            schema_version=9,
            domains={"dotfiles": {"coverage": "comprehensive", "entries": {"file": {f"/h/f{i:03d}": {"state": "absent"} for i in range(n_changed)}}}},
        )
        new = _goal_v10(
            schema_version=10,
            domains={
                "dotfiles": {
                    "coverage": "comprehensive",
                    "entries": {"file": {f"/h/f{i:03d}": {"state": "absent", "note": value} for i in range(n_changed)}},
                }
            },
        )
        diff = {"version_bump": {"old": 9, "new": 10}}
        return _render_ex(_stub_vc(new), baseline=old, diff=diff, is_readoption=True)

    def test_readoption_entry_budget_boundary_and_value_bound(self) -> None:
        # device-trust is identical in both goals, so only the dotfiles entries are changed entries
        _d, _s, dc64 = self._readoption(64)
        self.assertTrue(dc64.complete, dc64.reason_codes())
        doc65, _s, dc65 = self._readoption(65)
        self.assertEqual(dc65.to_doc()["reasons"], [{"code": "readoption_omitted", "count": 1, "scope": "readoption"}])
        self.assertTrue(doc65["readoption_scope"]["truncated"])  # the structured flag still exists and agrees
        _d, _s, dc_val_ok = self._readoption(1, value="v" * 400)
        self.assertTrue(dc_val_ok.complete)
        doc_val, _s, dc_val = self._readoption(1, value="v" * 600)
        self.assertEqual(dc_val.to_doc()["reasons"], [{"code": "readoption_truncated", "count": 1, "scope": "readoption"}])
        self.assertTrue(doc_val["readoption_scope"]["truncated"])

    def test_readoption_32_kib_budget_omits_and_is_flagged(self) -> None:
        # many sizeable entries exhaust the 32 KiB budget before the 64-entry cap
        doc, _s, dc = self._readoption(60, value="w" * 500)
        self.assertGreater(doc["readoption_scope"]["omitted_entry_changes"], 0)
        self.assertIn("readoption:readoption_omitted", dc.reason_codes())

    def test_verdict_is_embedded_in_the_hashed_briefing_for_v11_only(self) -> None:
        # schema < 11: no new key, digest of legacy briefings unchanged by this feature
        doc, _sha, _dc = _render_ex(_stub_vc(_goal_v10(), pinned=True), baseline=_goal_v10(), diff=_hunk_diff(1))
        self.assertNotIn("display_completeness", json.dumps(doc))
        # unpinned + schema < 11: the verdict is not even computed
        _doc, _sha, dc_none = _render_ex(_stub_vc(_goal_v10(), pinned=False), baseline=_goal_v10(), diff=_hunk_diff(40))
        self.assertIsNone(dc_none)


# ---------------------------------------------------------------------------
# 5. The gate helper
# ---------------------------------------------------------------------------


class TestRequireCompleteDisplayGate(unittest.TestCase):
    def _cfg(self, pinned: bool) -> Any:
        return types.SimpleNamespace(require_complete_display=pinned)

    def test_unpinned_device_never_refuses(self) -> None:
        bad = _contract().DisplayCompleteness.of([("entry_cap_exceeded", "hunks", 9)])
        for verdict in (bad, None, "garbage"):
            _DV._require_complete_display(self._cfg(False), verdict, what="x")

    def test_pinned_device_refuses_incomplete_missing_and_foreign_verdicts(self) -> None:
        c = _contract()
        _DV._require_complete_display(self._cfg(True), c.DisplayCompleteness.of(()), what="x")
        with self.assertRaises(_DV.DeviceValidateError) as cm:
            _DV._require_complete_display(
                self._cfg(True), c.DisplayCompleteness.of([("entry_cap_exceeded", "hunks", 1)]), what="propose"
            )
        self.assertEqual(cm.exception.code, "display_incomplete")
        self.assertEqual(cm.exception.details, {"display_incomplete_reasons": ["hunks:entry_cap_exceeded"]})
        self.assertIn("hunks:entry_cap_exceeded", str(cm.exception))
        for foreign in (None, {"complete": True, "reasons": []}, True, "complete"):
            with self.assertRaises(_DV.DeviceValidateError) as cm2:
                _DV._require_complete_display(self._cfg(True), foreign, what="accept")
            self.assertEqual(cm2.exception.code, "display_incomplete", repr(foreign))


# ---------------------------------------------------------------------------
# 6. The device-pinned flag (`require_complete_display`)
# ---------------------------------------------------------------------------


class TestDeviceConfigPin(unittest.TestCase):
    def _init(self, root: Path, **kw: Any) -> dict[str, Any]:
        kr = _H._make_tuf_keyring()
        kw.setdefault("max_schema_version", 11)
        return _DV.init_device_state(
            root / "state",
            bootstrap_root_bytes=kr["root_v1"],
            host_id="mac-dc204",
            host_key=HOST_KEY,
            expected_supervisor="launchd",
            now=NOW,
            **kw,
        )

    def test_flag_roundtrips_and_is_reported_only_when_set(self) -> None:
        with _env():
            td, root = _tmp_root()
            self.addCleanup(td.cleanup)
            rep = self._init(root, require_complete_display=True, rollback_anchor_path=root / "anchor.json")
            self.assertIs(rep.get("require_complete_display"), True)
            raw = (root / "state" / "device-config.json").read_bytes()
            cfg = _DV.DeviceConfig.from_bytes(raw)
            self.assertTrue(cfg.require_complete_display)
            self.assertEqual(json.loads(raw)["require_complete_display"], True)
            td2, root2 = _tmp_root()
            self.addCleanup(td2.cleanup)
            rep2 = self._init(root2, rollback_anchor_path=root2 / "anchor.json")
            self.assertNotIn("require_complete_display", rep2)
            cfg2 = _DV.DeviceConfig.from_bytes((root2 / "state" / "device-config.json").read_bytes())
            self.assertFalse(cfg2.require_complete_display)
            self.assertNotIn("require_complete_display", cfg2.to_dict())

    def test_flag_needs_a_v11_capable_device(self) -> None:
        with _env():
            td, root = _tmp_root()
            self.addCleanup(td.cleanup)
            with self.assertRaises(_DV.DeviceValidateError) as cm:
                self._init(root, max_schema_version=9, require_complete_display=True)
            self.assertEqual(cm.exception.code, "usage_error")
            self.assertFalse((root / "state" / "device-config.json").exists())
        # a tampered config pinning the flag on a pre-v11 device is an integrity error, not a silent no-op
        cfg = _DV.DeviceConfig(
            host_id="mac-dc204", host_key=HOST_KEY, max_schema_version=9, expected_supervisor=None,
            created_at="2026-12-02T16:00:00Z", require_complete_display=True,
        )
        with self.assertRaises(_DV.DeviceValidateError) as cm2:
            _DV.DeviceConfig.from_bytes(_H._TUF.jcs_bytes(cfg.to_dict()))
        self.assertEqual(cm2.exception.code, "integrity_error")

    def test_non_boolean_flag_is_an_integrity_error(self) -> None:
        cfg = _DV.DeviceConfig(
            host_id="mac-dc204", host_key=HOST_KEY, max_schema_version=11, expected_supervisor=None,
            created_at="2026-12-02T16:00:00Z",
        ).to_dict()
        for bad in (1, "true", None, []):
            cfg["require_complete_display"] = bad
            with self.assertRaises(_DV.DeviceValidateError, msg=repr(bad)):
                _DV.DeviceConfig.from_bytes(_H._TUF.jcs_bytes(cfg))

    def test_cli_exposes_the_switch_on_init_and_bootstrap_preview(self) -> None:
        src = (REPO / "tools" / "tendcf_validate.py").read_text(encoding="utf-8")
        self.assertEqual(src.count('"--require-complete-display"'), 2)
        self.assertIn("require_complete_display=bool(args.require_complete_display)", src)


# ---------------------------------------------------------------------------
# 7. End to end: BOTH boundaries on a real v11 device (propose / preview before approval; accept on the device)
# ---------------------------------------------------------------------------


class _MultiFileDevice(_Device):
    """A `_Device` whose goal manages `N_FILES` files (one hunk per file when `release2` rewrites them all)."""

    N_FILES = 1

    def goal(self, content: bytes) -> dict[str, Any]:
        files: dict[str, Any] = {}
        for i in range(self.N_FILES):
            raw = self._file_content(content, i)
            files[os.fspath(self.home / f"f{i:03d}.txt")] = {
                "state": "present",
                "bundle": "dotfiles",
                "owner": CUR_USER,
                "group": CUR_GROUP,
                "mode": "0644",
                "conflict_policy": "refuse",
                "content": {"blob": {"sha256": _sha(raw), "size_bytes": len(raw)}},
            }
        goal = _H._build_v11_goal(policy_tar_bytes=self.pol, files=files)
        goal["domains"]["device-trust"]["entries"]["advisor-key"][_U.ADVISOR_KEY] = {
            "role": "covered-signer",
            "state": "present",
        }
        return goal

    @staticmethod
    def _file_content(content: bytes, i: int) -> bytes:
        return content + b"file %d\n" % i

    def _release(self, rel_dir: Path, version: int, content: bytes) -> Path:
        _H._write_v11_release_dir(
            rel_dir,
            kr=self.kr,
            version=version,
            host_id=_U.HOST_ID,
            policy_tar_bytes=self.pol,
            goal_doc=self.goal(content),
            blobs={_sha(self._file_content(content, i)): self._file_content(content, i) for i in range(self.N_FILES)},
        )
        return rel_dir


def _device_cls(n_files: int) -> type[_MultiFileDevice]:
    return type(f"_Device{n_files}", (_MultiFileDevice,), {"N_FILES": n_files})


class _E2EBase(unittest.TestCase):
    def _device(self, n_files: int, flags: dict[str, bool] | None) -> _MultiFileDevice:
        td, root = _tmp_root()
        self.addCleanup(td.cleanup)
        anchor_dir = root / "anchor_domain"
        anchor_dir.mkdir(mode=0o700)
        with _env():
            return _device_cls(n_files)(root, anchor=anchor_dir / "anchor.json", flags=flags, same_fs=True, apply=False)

    kw: dict[str, Any] = {"allow_same_fs_anchor": True, "now": NOW}

    def propose(self, dev: Any, rel: Path, **extra: Any) -> dict[str, Any]:
        return _DV.propose_release(dev.state, release_source=rel, **self.kw, **extra)


class TestPilotProposeBoundary(_E2EBase):
    PIN = {"require_complete_display": True}

    def test_unpinned_device_proposes_even_33_hunks_and_reports_the_gap(self) -> None:
        dev = self._device(33, None)
        with _env():
            rel2 = dev.release2(b"v2\n")
            prop = self.propose(dev, rel2)
            self.assertEqual(prop["status"], "proposed")
            dc = _DC.from_doc(prop["briefing"]["v11_briefing"]["display_completeness"])
            self.assertEqual(dc.to_doc()["reasons"], [{"code": "entry_cap_exceeded", "count": 1, "scope": "hunks"}])

    def test_pinned_device_32_hunks_accepted_33_hunks_refused_before_any_nonce(self) -> None:
        dev32 = self._device(32, self.PIN)
        with _env():
            prop32 = self.propose(dev32, dev32.release2(b"v2\n"))
            self.assertEqual(prop32["status"], "proposed")
            self.assertIsNotNone(prop32["nonce"])
            self.assertEqual(prop32["briefing"]["v11_briefing"]["display_completeness"], {"complete": True, "reasons": []})
        dev33 = self._device(33, self.PIN)
        with _env():
            rel2 = dev33.release2(b"v2\n")
            before = _core_snapshot(dev33.state)
            for call in (
                lambda: self.propose(dev33, rel2),
                lambda: _DV.preview_release(dev33.state, release_source=rel2, **self.kw),
            ):
                with self.assertRaises(_DV.DeviceValidateError) as cm:
                    call()
                self.assertEqual(cm.exception.code, "display_incomplete")
                self.assertIn("hunks:entry_cap_exceeded", str(cm.exception))
            # refused before any nonce was issued: the approval store, HWM and active generation are untouched
            self.assertEqual(_core_snapshot(dev33.state), before)

    def test_pinned_device_refuses_truncated_binary_and_oversized_file_content(self) -> None:
        dev = self._device(1, self.PIN)
        cases = {
            "lines": (_lines(300), "file:diff_lines_cap"),
            "bytes": (b"y" * 20000 + b"\n", "file:diff_bytes_cap"),
            "binary": (b"\xff\xfe\x00 not utf-8", "file:content_binary"),
            "oversized": (b"z" * (_V11S4.MAX_DIFF_INPUT_BYTES + 1), "file:content_oversized"),
        }
        with _env():
            for name, (content, reason) in cases.items():
                rel2 = dev.release2(content)
                with self.assertRaises(_DV.DeviceValidateError, msg=name) as cm:
                    self.propose(dev, rel2)
                self.assertEqual(cm.exception.code, "display_incomplete", name)
                self.assertIn(reason, str(cm.exception), name)
                shutil.rmtree(dev.root / "rel2")
            # a small ordinary text change still proposes on the same pinned device
            ok = self.propose(dev, dev.release2(b"small change\n"))
            self.assertEqual(ok["status"], "proposed")

    def test_first_adoption_on_a_pinned_device_is_checked_too(self) -> None:
        td, root = _tmp_root()
        self.addCleanup(td.cleanup)
        anchor_dir = root / "anchor_domain"
        anchor_dir.mkdir(mode=0o700)
        # Build a device that is initialised but has no baseline yet: 65 files > the 64-entry initial display cap.
        cls = _device_cls(65)
        kr = _H._make_tuf_keyring()
        with _env():
            state = root / "state"
            home = root / "home"
            home.mkdir(mode=0o755)
            _DV.init_device_state(
                state, bootstrap_root_bytes=kr["root_v1"], host_id=_U.HOST_ID, host_key=HOST_KEY, max_schema_version=11,
                expected_supervisor="launchd", bootstrap_owner_keys=(_U.OWNER_KEY,), rollback_anchor_path=anchor_dir / "a.json",
                now=NOW, require_complete_display=True,
            )
            dev = cls.__new__(cls)  # reuse only the goal/release builders, not the committed-device constructor
            dev.root, dev.kr, dev.state, dev.home = root, kr, state, home
            dev.pol = _H._build_tar({"promises.cf": (0o644, b"# policy v1\n")}, prefix="policy/")
            rel1 = dev._release(root / "rel1", 1, b"v1\n")
            with self.assertRaises(_DV.DeviceValidateError) as cm:
                _DV.propose_release(
                    state, release_source=rel1, confirmed_domains=_U.DOMAINS, allow_same_fs_anchor=True, now=NOW
                )
            self.assertEqual(cm.exception.code, "display_incomplete")
            self.assertIn("initial:entry_cap_exceeded", str(cm.exception))


class TestPilotAcceptBoundary(_E2EBase):
    """Device-side acceptance recomputes the verdict itself; a matching signed `briefing_sha256` is not enough."""

    def _obtain_incomplete_proposal(self, n_files: int, flags: dict[str, bool] | None) -> tuple[_MultiFileDevice, Path, dict[str, Any]]:
        dev = self._device(n_files, flags)
        rel2 = dev.release2(b"v2\n")
        prop = self.propose(dev, rel2)
        return dev, rel2, prop

    def test_adversarial_signed_matching_briefing_over_33_hunks_is_refused_on_a_pinned_device(self) -> None:
        with _env():
            # The proposal (nonce + briefing digest) came from a path that did not apply the pin (e.g. an older or
            # unpinned renderer); the owner then signed it. The device is pinned (N6/E10) when it is asked to accept.
            dev, rel2, prop = self._obtain_incomplete_proposal(33, None)
            dc = _DC.from_doc(prop["briefing"]["v11_briefing"]["display_completeness"])
            self.assertFalse(dc.complete)
            record = _per_change_record(prop, seq=2, briefing=True)
            dev.rewrite_config(require_complete_display=True)
            before = _core_snapshot(dev.state)
            with self.assertRaises(_DV.DeviceValidateError) as cm:
                _DV.accept_release(dev.state, release_source=rel2, record_bytes=record, **self.kw)
            self.assertEqual(cm.exception.code, "display_incomplete")  # NOT briefing_sha256_mismatch: the digest matches
            self.assertIn("hunks:entry_cap_exceeded", str(cm.exception))
            self.assertEqual(_core_snapshot(dev.state), before)  # nonce unconsumed, nothing activated

    def test_control_same_signed_proposal_applies_on_an_unpinned_device(self) -> None:
        with _env():
            dev, rel2, prop = self._obtain_incomplete_proposal(33, None)
            res = _DV.accept_release(dev.state, release_source=rel2, record_bytes=_per_change_record(prop, seq=2, briefing=True), **self.kw)
            self.assertEqual(res["decision"], "applied", res)

    def test_adversarial_truncated_file_diff_is_refused_on_accept(self) -> None:
        with _env():
            dev = self._device(1, None)
            rel2 = dev.release2(_lines(300))
            prop = self.propose(dev, rel2)
            self.assertFalse(_DC.from_doc(prop["briefing"]["v11_briefing"]["display_completeness"]).complete)
            record = _per_change_record(prop, seq=2, briefing=True)
            dev.rewrite_config(require_complete_display=True)
            with self.assertRaises(_DV.DeviceValidateError) as cm:
                _DV.accept_release(dev.state, release_source=rel2, record_bytes=record, **self.kw)
            self.assertEqual(cm.exception.code, "display_incomplete")
            self.assertIn("file:diff_lines_cap", str(cm.exception))

    def test_complete_32_hunk_release_applies_on_a_pinned_device(self) -> None:
        with _env():
            dev = self._device(32, {"require_complete_display": True})
            rel2 = dev.release2(b"v2\n")
            prop = self.propose(dev, rel2)
            res = _DV.accept_release(dev.state, release_source=rel2, record_bytes=_per_change_record(prop, seq=2, briefing=True), **self.kw)
            self.assertEqual(res["decision"], "applied", res)

    def test_rejecting_an_incomplete_briefing_is_still_allowed(self) -> None:
        with _env():
            dev, rel2, prop = self._obtain_incomplete_proposal(33, None)
            dev.rewrite_config(require_complete_display=True)
            res = _DV.accept_release(
                dev.state,
                release_source=rel2,
                record_bytes=_per_change_record(prop, seq=2, briefing=True, verdict="reject", refused=["dotfiles"]),
                **self.kw,
            )
            self.assertEqual(res["decision"], "rejected", res)


if __name__ == "__main__":
    unittest.main()
