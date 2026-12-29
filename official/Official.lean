import Official10
import Zarankiewicz1617.Main

/-!
Direct bridge combining `Zarankiewicz15.official_upper145` from
`yuon145/zarankiewicz-15-4-lean` (commit `bf61568638dc4dde8e34e8462eccf5438e3e4729`,
`lean/optional/Official10.lean`) with `Zarankiewicz1617.upper163_of_upper145` and
`Zarankiewicz1617.upper181_of_upper145` to expose the exact Leaps in Bounds
statements without conversion.
-/

namespace Zarankiewicz1617

/-- `z(16, 16; 4, 4) <= 163` in the exact `LeapsInBounds.Zarankiewicz.UpperBound` formulation. -/
theorem official_upper163 : LeapsInBounds.Zarankiewicz.UpperBound 16 4 163 :=
  @upper163_of_upper145 (@Zarankiewicz15.official_upper145)

/-- `z(17, 17; 4, 4) <= 181` in the exact `LeapsInBounds.Zarankiewicz.UpperBound` formulation. -/
theorem official_upper181 : LeapsInBounds.Zarankiewicz.UpperBound 17 4 181 :=
  @upper181_of_upper145 (@Zarankiewicz15.official_upper145)

end Zarankiewicz1617
