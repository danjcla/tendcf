import Lake
open Lake DSL

package «formal-oracle» where
  version := v!"0.1.0"

lean_lib Oracle

@[default_target]
lean_exe «formal-oracle» where
  root := `Main
