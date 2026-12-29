import Zarankiewicz1617.Complete
import Zarankiewicz1617.Terminals16
import Zarankiewicz1617.Comp16.Shard00
import Zarankiewicz1617.Comp16.Shard01
import Zarankiewicz1617.Comp16.Shard02
import Zarankiewicz1617.Comp16.Shard03

namespace Zarankiewicz1617.Case16.Comp
open Zarankiewicz1617.Complete

set_option maxRecDepth 2000

theorem all_terminals_impossible (i : Nat) (hi : i < terminals.size) :
    NoCompletion 16 164 (colsOfRows 16 (terminals[i]'hi)) := by
  have hsz : terminals.size = 33 := rfl
  if h0 : i < 9 then
    exact checkTerminalRange_sound shard_00_ok (i := i) (by omega) (by omega) hi
  else if h1 : i < 18 then
    exact checkTerminalRange_sound shard_01_ok (i := i) (by omega) (by omega) hi
  else if h2 : i < 27 then
    exact checkTerminalRange_sound shard_02_ok (i := i) (by omega) (by omega) hi
  else
    exact checkTerminalRange_sound shard_03_ok (i := i) (by omega) (by omega) hi

end Zarankiewicz1617.Case16.Comp
