import GMP.Screen.Exact
import GMP.SpanCheck.Criterion

/-!
# A bound on the reverse scan in terms of the number of usable types

If q pairs have been accepted, each component contains at most 2q+1
vertices. Hence the depth of a walk is at most the binary logarithm
of 2q+1. At every prefix q is bounded by the number of distinct usable
types. The same prefix also fits on the active vertices. Neither
bound grows because of multiplicities or isolated vertices. In
particular a fixed number of usable types gives a linear bound.

The bound is on the actual events through dispatch. No simplification
pass is run to compute this estimate.
-/

namespace GMP.RawUpper

open Greedy Reduction.ArrayCode

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {J : Finset (Fin m)} {c : Color n} {d : Cells}

private theorem types (hf : G.Feasible J) : J.card ≤ G.retained.card := by
  obtain ⟨T,sub,_,eq⟩ := G.representatives_cover hf
  rw [← eq]
  exact Finset.card_le_card sub

/-- Even though this trial precedes reduction, its selected pairs
can be represented on the active vertices of the reduced graph. -/
private theorem active_bound (hf : G.Feasible J) :
    2*J.card+1 ≤ max 1 G.active.card := by
  obtain ⟨K,hK,eq⟩ := G.pack.cover hf
  by_cases empty : K.card = 0
  · omega
  have ne : (Instance.positions K).Nonempty := by
    apply Finset.card_pos.mp
    rw [Instance.card_positions]
    omega
  have col := G.pack.reduced.card_lt_touched ne (G.pack.reduced.independent_of_forest hK)
  have hv : (G.pack.reduced.touched (Instance.positions K)).card ≤ G.active.card := by
    simpa using (G.pack.reduced.touched (Instance.positions K)).card_le_univ
  rw [Instance.card_positions] at col
  omega

def limit (G : Instance (Fin n) (Fin m)) :=
  min (2*G.retained.card+1) (max 1 G.active.card)

/-- The differences from the root are independent on the other
vertices in the component. Each lies in the selected edge span. -/
private theorem tree_size (st : Greedy.State G J c d) (v : Fin n) :
    (component c (c v)).card ≤ 2*J.card+1 := by
  let U := (component c (c v)).erase (c v)
  let b : ↥U → Greedy.Vector n := fun i => diff i.val (c v)
  have li : LinearIndependent (ZMod 2) b := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have ne : c v ≠ i.val := (Finset.mem_erase.mp i.property).1.symm
    have entry (j : ↥U) : b j i.val = if j = i then 1 else 0 := by
      simp only [b,diff,point,Pi.sub_apply,ne,ite_false,sub_zero,Subtype.ext_iff]
    have col (j : ↥U) : (f j • b j) i.val = if j = i then f j else 0 := by
      rw [Pi.smul_apply,entry]
      split <;> simp
    have eq := congrFun hf i.val
    simp only [Finset.sum_apply,col,Pi.zero_apply] at eq
    simpa using eq
  have sub : Submodule.span (ZMod 2) (Set.range b) ≤ space G (Instance.positions J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : c i.val = c v := mem_component.mp (Finset.mem_erase.mp i.property).2
    have edge := st.colors.path i.val
    rw [h] at edge
    exact edge
  have le := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_coe,SpanCheck.dimension st.feasible] at le
  have root : c v ∈ component c (c v) := mem_component.mpr (st.valid.fixed v)
  rw [← Finset.card_erase_add_one root]
  exact Nat.add_le_add_right le 1

/-- The strict links on the actual parent walk double the stored
weight at each step, up to the weight of the component root. -/
private theorem doubled (ok : Greedy.Valid c d) (f : ℕ) (v : Fin n)
    (enough : n < 2^f * weight d v) :
    2^Screen.depth d.1 f v.val * weight d v ≤ weight d (c v) := by
  induction f generalizing v with
  | zero =>
    rw [pow_zero,one_mul] at enough
    exact (not_lt_of_ge (ok.bounded v) enough).elim
  | succ f ih =>
    by_cases ev : c v = v
    · simp [Screen.depth,(ok.root v ev).1,ev]
    obtain ⟨u,step,same,grow⟩ := ok.link v ev
    have ne : u.val ≠ v.val := by
      intro e
      rw [Fin.ext e] at grow
      have := ok.positive v
      omega
    rw [pow_succ,mul_assoc] at enough
    have up := ih u (enough.trans_le (Nat.mul_le_mul_left _ grow))
    rw [same] at up
    rw [Screen.depth,step,ite_eq_right ne,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ grow).trans up

theorem walk (st : Greedy.State G J c d) (v : Fin n) :
    Screen.depth d.1 n v.val ≤ Nat.log 2 (limit G) := by
  have enough : n < 2^n * weight d v :=
    Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (st.valid.positive v))
  have cost := doubled st.valid n v enough
  rw [(st.valid.root _ (st.valid.fixed v)).2] at cost
  have k := types st.feasible
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2^Screen.depth d.1 n v.val ≤ 2^Screen.depth d.1 n v.val * weight d v :=
      Nat.le_mul_of_pos_right _ (st.valid.positive v)
    _ ≤ (component c (c v)).card := cost
    _ ≤ 2*J.card+1 := tree_size st v
    _ ≤ limit G := le_min (by omega) (active_bound st.feasible)

theorem links (G : Instance (Fin n) (Fin m)) :
    Screen.totalDepth (GMP.encode G) m m ≤ 4*m*Nat.log 2 (limit G) := by
  let b := Nat.log 2 (limit G)
  unfold Screen.totalDepth
  calc
    _ ≤ ∑ _i ∈ Finset.range m, 4*b := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have lt := Finset.mem_range.mp hi
      obtain ⟨_,_,⟨_,_,st⟩,_⟩ := Screen.running G i lt.le
      let p : Fin m := ⟨m-(i+1),by omega⟩
      have read : readPair (GMP.encode G).2 (m-(i+1)) = (raw G p,18) := readPair_eq G p
      have one (e : Fin n × Fin n) :
          Screen.depth (Screen.prefixRun (GMP.encode G) m i).1.2.1.1 n e.1.val +
          Screen.depth (Screen.prefixRun (GMP.encode G) m i).1.2.1.1 n e.2.val ≤ 2*b := by
        rw [two_mul]
        exact Nat.add_le_add (walk st e.1) (walk st e.2)
      have hn : (GMP.encode G).1 = n := rfl
      simp only [read,hn,Screen.pairDepth,raw,pairIndex,edgeIndex]
      have left := one (G.edge (p,false))
      have right := one (G.edge (p,true))
      omega
    _ = _ := by simp [b,Nat.mul_assoc,Nat.mul_left_comm]

/-- Including the assignment and guard, all accepted and rejected
trials and the final mask count, on either branch. -/
theorem bounded (G : Instance (Fin n) (Fin m)) :
    let k := G.retained.card
    (Screen.front.eval (GMP.encode G)).2.length + 2 ≤
      31 + 10*n + 96*m + 33*k + 28*m*Nat.log 2 (limit G) := by
  dsimp only
  obtain ⟨J,hf,res,_⟩ := Screen.front_spec G
  have k := types hf
  have price := Screen.exact_price G
  simp only [res,decode_mask] at price
  have d := links G
  rw [show 28*m*Nat.log 2 (limit G) =
      7*(4*m*Nat.log 2 (limit G)) by ring]
  omega

#print axioms bounded

end GMP.RawUpper
