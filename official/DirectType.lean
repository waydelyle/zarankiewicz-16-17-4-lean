import LeapsInBounds.Statements.Zarankiewicz
import Zarankiewicz1617.Main

set_option pp.notation false

/-!
Direct syntactic type check confirming `upper163_of_upper145` and `upper181_of_upper145`
match `LeapsInBounds.Zarankiewicz.UpperBound` directly with no conversion lemmas,
tactics, or typeclass search.
-/

namespace Zarankiewicz1617.DirectTypeAudit

theorem checked_upper163_of_145 :
    LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 →
    LeapsInBounds.Zarankiewicz.UpperBound 16 4 163 :=
  @Zarankiewicz1617.upper163_of_upper145

theorem checked_upper181_of_145 :
    LeapsInBounds.Zarankiewicz.UpperBound 15 4 145 →
    LeapsInBounds.Zarankiewicz.UpperBound 17 4 181 :=
  @Zarankiewicz1617.upper181_of_upper145

end Zarankiewicz1617.DirectTypeAudit

#check @Zarankiewicz1617.upper163_of_upper145
#check @Zarankiewicz1617.upper181_of_upper145
#print axioms Zarankiewicz1617.upper163_of_upper145
#print axioms Zarankiewicz1617.upper181_of_upper145
