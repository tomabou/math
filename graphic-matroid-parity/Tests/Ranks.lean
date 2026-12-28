import GMP.Queries.Ranks.Factory

namespace GMP.Queries.Ranks.Examples

def left : (ℕ × ℕ) × ℕ × ℕ := ((0,3),7,8)
def right : (ℕ × ℕ) × ℕ × ℕ := ((2,5),9,9)

#guard (detect 2 2 (left,right)).1
#guard (detect 2 2 (left,right)).2 == 81
#guard !(detect 2 1 (left,((1,1) : ℕ × ℕ))).1
#guard (detect 2 1 (left,((1,1) : ℕ × ℕ))).2 == 41
#guard (detect 1 1 (((3,7) : ℕ × ℕ),((3,7) : ℕ × ℕ))).1
#guard (detect 1 1 (((3,7) : ℕ × ℕ),((3,7) : ℕ × ℕ))).2 == 21
#guard (detect 1 0 (((0,0) : ℕ × ℕ),(1 : ℕ))).2 == 11
#guard !(detect 1 0 (((0,0) : ℕ × ℕ),(1 : ℕ))).1

#print axioms detect_value
#print axioms Port.direct_result
#print axioms Port.reader_checked
#print axioms checked
#print axioms one
#print axioms two

end GMP.Queries.Ranks.Examples
