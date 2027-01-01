import FastLDMI.Numeric.Entry.Restore

/-!
# Layout of an auxiliary price edge

Every true edge gets one terminal at each endpoint. Unused slots are
co-located. The two prices add to the length. These three local facts
imply the global parity of every positive cut, the exact contribution
of all auxiliary prices, and parity compatibility of the lower endpoints.
-/

open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI.Numeric

namespace Tree

variable {T V : Type}

theorem metric_parity (B : Tree T V) (x y z : V) :
    ∃ k : ℕ, B.metric x y + B.metric y z = B.metric x z + (k + k) := by
  refine ⟨∑ e ∈ B.edges, if B.split e x y ∧ B.split e y z then B.len e else 0,?_⟩
  unfold metric
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [split]
  by_cases hx : B.side e x = true <;> by_cases hy : B.side e y = true <;>
    by_cases hz : B.side e z = true <;> simp_all

theorem metric_comm (B : Tree T V) (x y : V) : B.metric x y = B.metric y x := by
  unfold metric
  exact sum_congr rfl (fun e _ => by simp [split,ne_comm])

end Tree

namespace Entry

variable {V I K : Type} [DecidableEq V] [Fintype V] {R : Tree (V ⊕ V) V}

def extent (R : Tree (V ⊕ V) V) (e : V) := if e ∈ R.edges then R.len e else 0

structure Layout (R : Tree (V ⊕ V) V) : Prop where
  shape : R.Shape
  upper : ∀ e ∈ R.edges, R.pos (inl e) = R.src e
  lower : ∀ e ∈ R.edges, R.pos (inr e) = R.dst e
  unused : ∀ e ∉ R.edges, R.pos (inl e) = R.pos (inr e)

namespace Layout

variable (h : Layout R)
include h

omit [Fintype V] [DecidableEq V] in
theorem side {e : V} (he : e ∈ R.edges) (j : V) :
    R.split e (R.pos (inl j)) (R.pos (inr j)) ↔ e = j := by
  by_cases a : j ∈ R.edges
  · rw [h.upper _ a,h.lower _ a]
    exact h.shape.cuts _ he _ a
  rw [h.unused _ a]
  simp [Tree.split,show e ≠ j by rintro rfl; exact a he]

omit [Fintype V] in
theorem span (j : V) :
    R.metric (R.pos (inl j)) (R.pos (inr j)) = extent R j := by
  unfold Tree.metric extent
  have eq : (∑ e ∈ R.edges, if R.split e (R.pos (inl j)) (R.pos (inr j))
      then R.len e else 0) = ∑ e ∈ R.edges, if e = j then R.len e else 0 := by
    apply sum_congr rfl
    intro e he
    simp [h.side he j]
  rw [eq,sum_ite_eq']

theorem odd : R.OddCuts univ := by
  intro e he _
  let U := univ.filter fun j => R.side e (R.pos (inl j))
  let D := univ.filter fun j => R.side e (R.pos (inr j))
  have eq : R.sideSet e = U.disjSum D := by
    ext i
    cases i <;> simp [Tree.side_mem,U,D]
  have one : U ∆ D = {e} := by
    ext j
    simp only [mem_symmDiff,U,D,mem_filter,mem_univ,true_and,mem_singleton]
    rw [eq_comm (a:=j) (b:=e),← h.side he j]
    unfold Tree.split
    cases R.side e (R.pos (inl j)) <;> cases R.side e (R.pos (inr j)) <;> simp
  change (R.sideSet e).card % 2 = _
  rw [eq,card_disjSum,← parity_xor,one,card_singleton]

end Layout

/-- The data for all pointer slots of an expanded forest. Only the
effective contact and coefficient tables contain field elements. -/
structure Canopy (V I K : Type) where
  tree : Tree (V ⊕ V) V
  site : I → V
  contact : Mat (Axes V I) K
  coeff : V → Axes V I → K
  q : Axes V I → ℤ

namespace Canopy

variable (P : Canopy V I K)

def atHigh : Axes V I → V
  | inl h => P.tree.pos (inl h)
  | inr (inl i) | inr (inr i) => P.site i

def lowPay (h : V) := (extent P.tree h : ℤ) - P.q (inl h)

def prices : Axes (V ⊕ V) I → ℤ
  | inl (inl h) => P.q (inl h)
  | inl (inr h) => P.lowPay h
  | inr i => P.q (inr i)

def head : Axes (V ⊕ V) I → Axes V I
  | inl (inl h) | inl (inr h) => inl h
  | inr i => inr i

theorem balance :
    Scaling.total (terminalSum P.prices) univ + P.tree.lengthSum = 0 := by
  have total : (∑ h, extent P.tree h) = P.tree.lengthSum := by
    simp [extent,Tree.lengthSum]
  unfold Scaling.total
  rw [← univ_disjSum_univ,sum_disjSum,← sum_add_distrib,← total,Nat.cast_sum]
  have eq (h : V) :
      terminalSum P.prices (inl h) + terminalSum P.prices (inr h) =
      -(extent P.tree h : ℤ) := by
    simp only [terminalSum,prices,lowPay]
    omega
  simp [eq]

omit [Fintype V] in
theorem touch (s : Layout P.tree) (x : Axes (V ⊕ V) I) :
    (P.prices x + P.q (head x) -
      (P.tree.metric (P.tree.place P.site x) (P.atHigh (head x)) : ℤ)) % 2 = 0 := by
  rcases x with (h|h)|(i|i)
  · simp [prices,head,atHigh,Tree.place,Tree.metric_self]
    omega
  · simp only [prices,head,atHigh,Tree.place,lowPay]
    rw [Tree.metric_comm,s.span]
    omega
  · simp [prices,head,atHigh,Tree.place,Tree.metric_self]
    omega
  · simp [prices,head,atHigh,Tree.place,Tree.metric_self]
    omega

theorem aligned [Fintype I] (s : Layout P.tree)
    (price : ∀ x y, (P.q x + P.q y -
      (P.tree.metric (P.atHigh x) (P.atHigh y) : ℤ)) % 2 = 0) :
    (P.tree.append P.site).Aligned univ P.prices := by
  intro x _ y _
  have a := P.touch s x
  have b := P.touch s y
  have c := price (head x) (head y)
  obtain ⟨u,l⟩ := P.tree.metric_parity (P.tree.place P.site x) (P.atHigh (head x))
    (P.atHigh (head y))
  obtain ⟨v,r⟩ := P.tree.metric_parity (P.tree.place P.site x) (P.atHigh (head y))
    (P.tree.place P.site y)
  rw [Tree.metric_comm] at b
  change (P.prices x + P.prices y -
    (P.tree.metric (P.tree.place P.site x) (P.tree.place P.site y) : ℤ)) % 2 = 0
  omega

end Canopy
end Entry
end FastLDMI.Numeric
