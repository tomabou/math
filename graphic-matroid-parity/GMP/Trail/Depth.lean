import GMP.Trail.Boundary

/-!
# Selecting a position by its remaining distance

The last doubling row stores the exact distance to the sentinel.
A search with cutoff equal to a specified distance therefore
finds the unique name at that distance, if present.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas} {z : Index}
  {q : Window} {x : Job}

def depth (k : ℕ) : Window := (true,k,0,0)

theorem distance (r : Ready z.2 z.1) (t : Follows z i l)
    (le : l.length ≤ z.2.1.size) : tally z i = l.length := by
  rw [tally,r.read le_rfl t]
  exact min_eq_right (le.trans r.limit)

theorem depth_test (r : Ready z.2 z.1) (t : Follows z i (j::l))
    (le : (j::l).length ≤ z.2.1.size) (k : ℕ) :
    accepts z (depth k) j = decide (k < (j::l).length) := by
  obtain rfl := show j = i from t.start
  have pos := t.valid List.mem_cons_self
  simp [accepts,depth,pos.1.ne',distance r t le]

theorem closer (r : Ready z.2 z.1) (t : Follows z i l)
    (le : l.length ≤ z.2.1.size) (small : l.length ≤ k) :
    ∀ j ∈ l, accepts z (depth k) j = false := by
  intro j mem
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  have tail := t.after
  rw [List.length_append] at le small
  rw [depth_test r tail (by omega)]
  exact decide_eq_false (by omega)

theorem farther (r : Ready z.2 z.1) (t : Follows z i (u++v))
    (le : (u++v).length ≤ z.2.1.size) :
    ∀ j ∈ u, accepts z (depth v.length) j = true := by
  intro j mem
  obtain ⟨w,l,rfl⟩ := List.append_of_mem mem
  rw [List.append_assoc,List.cons_append] at t le
  rw [List.length_append] at le
  rw [depth_test r t.after (by omega)]
  simp

theorem suffix (r : Ready z.2 z.1) (t : Follows z i (u++v))
    (le : (u++v).length ≤ z.2.1.size) :
    reaches z (depth v.length) i = front v := by
  refine boundary r t le (farther r t le) (closer r t.after ?_ le_rfl)
  rw [List.length_append] at le
  omega

theorem hit (r : Ready z.2 z.1) (t : Follows z i l)
    (le : l.length ≤ z.2.1.size) (m : j ∈ l) :
    reaches z (depth (tally z j)) i = j := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  have tail : Follows z j (j::v) := t.after
  rw [distance r tail (by rw [List.length_append] at le; omega)]
  exact suffix r t le

theorem end_of (r : Ready z.2 z.1) (t : Follows z i (u++[j]))
    (le : (u++[j]).length ≤ z.2.1.size) :
    reaches z (depth 1) i = j := by
  have act := suffix r t le
  rw [List.length_singleton,front,List.headD_cons] at act
  exact act

end GMP.Trail
