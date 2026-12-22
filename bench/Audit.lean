import Relations
import Lean

open Lean

-- Check transitive dependencies of the built library, including generated
-- declarations and private helpers. This file is not part of the library.
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Relations).isPrefixOf name then
      modules := modules.push name
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on unexpected axiom {ax}"
        checked := checked + 1
  for file in ← System.FilePath.readDir "Relations" do
    if file.path.extension == some "lean" then
      let mod := Name.str `Relations (file.path.fileStem.getD "")
      unless modules.contains mod do
        throwError "{mod} is missing from the Relations import graph"
  if checked == 0 then throwError "No Relations declarations found"
  logInfo m!"Checked {checked} declarations in {modules.size} modules"
