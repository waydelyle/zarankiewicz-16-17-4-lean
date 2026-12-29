import Zarankiewicz1617.Complete
import Zarankiewicz1617.Terminals17
import Zarankiewicz1617.Comp17.Shard00
import Zarankiewicz1617.Comp17.Shard01
import Zarankiewicz1617.Comp17.Shard02
import Zarankiewicz1617.Comp17.Shard03
import Zarankiewicz1617.Comp17.Shard04
import Zarankiewicz1617.Comp17.Shard05
import Zarankiewicz1617.Comp17.Shard06
import Zarankiewicz1617.Comp17.Shard07

namespace Zarankiewicz1617.Case17.Comp
open Zarankiewicz1617.Complete

set_option maxRecDepth 2000

theorem all_terminals_impossible (i : Nat) (hi : i < terminals.size) :
    NoCompletion 17 182 (colsOfRows 17 (terminals[i]'hi)) := by
  have hsz : terminals.size = 486 := rfl
  if h0 : i < 61 then
    exact checkTerminalRange_sound shard_00_ok (i := i) (by omega) (by omega) hi
  else if h1 : i < 122 then
    exact checkTerminalRange_sound shard_01_ok (i := i) (by omega) (by omega) hi
  else if h2 : i < 183 then
    exact checkTerminalRange_sound shard_02_ok (i := i) (by omega) (by omega) hi
  else if h3 : i < 244 then
    exact checkTerminalRange_sound shard_03_ok (i := i) (by omega) (by omega) hi
  else if h4 : i < 305 then
    exact checkTerminalRange_sound shard_04_ok (i := i) (by omega) (by omega) hi
  else if h5 : i < 366 then
    exact checkTerminalRange_sound shard_05_ok (i := i) (by omega) (by omega) hi
  else if h6 : i < 427 then
    exact checkTerminalRange_sound shard_06_ok (i := i) (by omega) (by omega) hi
  else
    exact checkTerminalRange_sound shard_07_ok (i := i) (by omega) (by omega) hi

end Zarankiewicz1617.Case17.Comp
