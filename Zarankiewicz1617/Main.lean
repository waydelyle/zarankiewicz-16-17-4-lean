import Zarankiewicz1617.Order16
import Zarankiewicz1617.Order17

/-!
Top-level unconditional implication theorems for `z(16, 16; 4, 4) <= 163` and
`z(17, 17; 4, 4) <= 181` relative to `LeapsInBounds.Zarankiewicz.UpperBound 15 4 145`.
-/

namespace Zarankiewicz1617

open LeapsInBounds.Zarankiewicz

/-- Conditional upper bound `z(16, 16; 4, 4) <= 163` from `z(15, 15; 4, 4) <= 145`. -/
theorem upper163_of_upper145 : UpperBound 15 4 145 → UpperBound 16 4 163 :=
  Order16.upper163_of_upper145

/-- Conditional upper bound `z(17, 17; 4, 4) <= 181` from `z(15, 15; 4, 4) <= 145`. -/
theorem upper181_of_upper145 (h145 : UpperBound 15 4 145) : UpperBound 17 4 181 :=
  Order17.upper181_of_upper163 (upper163_of_upper145 h145)

end Zarankiewicz1617
