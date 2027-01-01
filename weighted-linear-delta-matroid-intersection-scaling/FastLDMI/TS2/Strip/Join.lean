import FastLDMI.TS2.Strip.Valid

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}

variable {x y z : Rope V K}


namespace Cache
variable {p : Cache V K} {r : K × K}

theorem valid (c : Clean h B (s ∪ t)) (m : Cross B s t f g) (u : Whole h s) (v : Whole h t)
    (e : Reads x g r) (a : Valid B s y) (b : Valid B t (p.value x)) :
    Valid B (s ∪ t) ((p.next f g r x y).val.value x) := by
  by_cases l : y = []
  · rw [next_val,if_pos l,(a.empty.mp l),empty_union];exact b
  by_cases z : p.value x = []
  · rw [next_val,if_neg l,if_pos z,b.empty.mp z,union_empty]
    have zx := ((p.nil x).mp z).1
    subst x
    exact a
  have j : s.Nonempty := nonempty_iff_ne_empty.mpr (mt a.empty.mpr l)
  have k : t.Nonempty := nonempty_iff_ne_empty.mpr (mt b.empty.mpr z)
  refine ⟨?_,?_,?_⟩
  · rw [next_join,card_union_of_disjoint m.disjoint,add_comm]
    exact Nat.add_le_add a.size b.size
  · rw [← List.length_eq_zero_iff,next_join,Nat.add_eq_zero_iff,List.length_eq_zero_iff]
    simp [z,(j.mono (subset_union_left (s₁:=s) (s₂:=t))).ne_empty]
  · rw [next_val,if_neg l,if_neg z]
    intro _
    have w := mix_val p f e y
    exact attach a b j k (c.broken subset_union_left u j)
      (c.broken subset_union_right v k) m w.1 w.2.1
end Cache

end Strip

end
end FastLDMI.TS2
