import Lean.Data.Json
import Std.Data.HashSet

open Std.Internal.Parsec Std.Internal.Parsec.String

namespace Tendcf.Oracle

-- Walk the JSON token stream before constructing any JSON object. Use Lean's
-- string lexer for decoded key equality, including escapes and surrogate pairs.
mutual
  private partial def scanValue (depth : Nat) : Parser Unit := do
    let c ← peek!
    if (c == '{' || c == '[') && depth == 0 then
      fail "JSON nesting limit exceeded"
    match c with
    | '{' =>
      skip
      ws
      if (← peek!) == '}' then skip else scanObject (depth - 1) {}
    | '[' =>
      skip
      ws
      if (← peek!) == ']' then skip else scanArray (depth - 1)
    | '"' => skip *> discard Lean.Json.Parser.str
    | 't' => skipString "true"
    | 'f' => skipString "false"
    | 'n' => skipString "null"
    | _ => discard Lean.Json.Parser.num

  private partial def scanObject (depth : Nat) (keys : Std.HashSet String) : Parser Unit := do
    skipChar '"'
    let key ← Lean.Json.Parser.str
    if keys.contains key then
      fail s!"duplicate JSON object key {key.quote}"
    ws
    skipChar ':'
    ws
    scanValue depth
    ws
    match ← any with
    | '}' => pure ()
    | ',' => ws *> scanObject depth (keys.insert key)
    | _ => fail "expected ',' or '}' in object"

  private partial def scanArray (depth : Nat) : Parser Unit := do
    scanValue depth
    ws
    match ← any with
    | ']' => pure ()
    | ',' => ws *> scanArray depth
    | _ => fail "expected ',' or ']' in array"
end

def parseStrictJson (text : String) : Except String Lean.Json := do
  let scan := ws *> scanValue Lean.Json.Parser.maxDepth *> ws *> eof
  scan.run text
  Lean.Json.parse text

end Tendcf.Oracle
