import GMP.Trail

namespace GMP.Trail.Examples

/-- One singleton and two paths with a common suffix, repeated
levels, an empty suffix and a nonmonotone sequence of raw IDs. -/
def nodes : Bank :=
  #[(0,0,0,0),(6,4,0,0),(3,5,1,1),(2,0,0,2),(1,2,1,3),(4,0,3,4),(5,2,0,5)]

def table := (build nodes).1

#guard tally table 0 = 0
#guard tally table 1 = 4
#guard tally table 6 = 3
#guard reaches table (depth 1) 6 = 5
#guard reaches table (depth 0) 6 = 0
#guard reaches table (depth 2) 1 = 2
#guard reaches table (depth 4) 1 = 1
#guard reaches table (depth 9) 3 = 3
#guard reaches table (false,1,0,6) 1 = 4
#guard reaches table (false,2,0,6) 1 = 5
#guard reaches table (false,4,0,6) 1 = 0
#guard reaches table (false,4,0,4) 1 = 5
#guard reaches table (false,4,5,6) 6 = 2
#guard reaches table (false,4,0,0) 6 = 6
#guard reaches table (false,4,0,6) 0 = 0

#print axioms prepare_checked
#print axioms service
#print axioms mark_checked
#print axioms mark_price
#print axioms Valid.answer
#print axioms outside_checked
#print axioms outside_price
#print axioms Valid.outside_value
#print axioms project_checked
#print axioms project_price
#print axioms Valid.project_value
#print axioms Valid.project_real

end GMP.Trail.Examples
