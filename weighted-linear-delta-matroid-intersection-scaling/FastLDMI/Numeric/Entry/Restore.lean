import FastLDMI.Numeric.Entry.Prices

/-!
# From a realized forest to a new digit

The auxiliary matrix has ordinary contacts bounded by a tree metric,
with a pair at each original leaf. Its auxiliary terminal prices pay for
the lengths exactly. Restoring the orientation yields a fresh all-live
chart with the original completed family and the required potential.
-/

open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI.Numeric.Entry

open Scaling

variable {T I K V : Type} {p : Axes T I → ℤ} {A : Mat (Axes T I) K}
    {R : Tree T V} {a : I → V} {B : Finset I} {c w : I → ℤ}
    [DecidableEq I]

theorem mandatory_parity (even : ∀ i, pairSum p i % 2 = 0)
    (B : Finset I) (c : I → ℤ) (x : Axes T I) :
    terminalSum (restored B p c) x % 2 = p x % 2 := by
  rcases x with x|(i|i)
  · simp [terminalSum,restored,increment,transferPrice,storagePrice,locate]
  · by_cases h : i ∈ B <;>
      simp [terminalSum,restored,increment,transferPrice,storagePrice,locate,h]
  · have e := even i
    unfold pairSum at e
    by_cases h : i ∈ B <;>
      simp [terminalSum,restored,increment,transferPrice,storagePrice,locate,h]
    omega

variable [Fintype T] [Fintype I]

theorem restore_aligned (h : (R.append a).Aligned univ p) (B : Finset I) (c : I → ℤ) :
    (R.append a).Aligned univ (terminalSum (restored B p c)) := by
  have even (i : I) : pairSum p i % 2 = 0 :=
    h.same (i:=inr (inl i)) (j:=inr (inr i)) (mem_univ _) (mem_univ _) rfl
  intro x hx y hy
  have e := mandatory_parity even B c x
  have f := mandatory_parity even B c y
  have g := h _ hx _ hy
  omega

theorem terminal_total (matchPrice : pairSum p = change B w) (c : I → ℤ) :
    total (terminalSum (restored B p c)) univ =
      total (terminalSum p) univ + total w B := by
  have sums (i : I) :
      terminalSum (restored B p c) (inr (inl i)) +
      terminalSum (restored B p c) (inr (inr i)) =
      if i ∈ B then w i else 0 := by
    have fee := congrFun matchPrice i
    by_cases h : i ∈ B <;>
      simp [pairSum,change,h,terminalSum,restored,increment,transferPrice,storagePrice,locate] at fee ⊢ 
    omega
  have eq (t : T) :
      terminalSum (restored B p c) (inl t) = terminalSum p t := by
    simp [terminalSum,restored,increment,transferPrice,storagePrice,locate]
  unfold total
  rw [← univ_disjSum_univ,sum_disjSum,← univ_disjSum_univ (α:=I) (β:=I),sum_disjSum,← sum_add_distrib]
  simp only [eq,sums]
  rw [← sum_filter]
  simp

variable [DecidableEq T] [Field K]

/-- Realization certificate at the end of physical branch expansion.
The physical sign vector is supplied in doubled units. -/
structure Realized (R : Tree T V) (a : I → V) (A : Mat (Axes T I) K)
    (p : Axes T I → ℤ) (B : Finset I) (w : I → ℤ) (F : Finset I → Prop) : Prop where
  alt : Alt A
  tree : R.Shape
  pos : ∀ i, a i ∈ R.verts
  odd : R.OddCuts univ
  parity : (R.append a).Aligned univ p
  safe : Fits R a A p
  signs : pairSum p = change B w
  balanced : total (terminalSum p) univ + R.lengthSum = 0
  exact : ∀ s, Complete A s ↔ F (B ∆ s)

namespace Realized

variable {F : Finset I → Prop} (r : Realized R a A p B w F)
include r

theorem family : Complete (orient A B) = F := by
  funext d
  apply propext
  rw [complete_orient r.alt,r.exact,xor_cancel]

theorem potential (c w' : I → ℤ) (l : ℤ) :
    let p' := restored B p c
    let x := beginFace (orient A B) c (terminalSum p') l
    (x.snap (R.append a)).potential w' = total w B := by
  dsimp only
  rw [initialPotential,terminal_total r.signs]
  change _ + (R.lengthSum : ℤ) = _
  have := r.balanced
  omega

theorem valid (ok : ∃ s, F s) {b : I → ℤ} {l : ℤ}
    (increase : ∀ i, w i ≤ marked b (fun _ => l) i) :
    let c := marked b (fun _ => l)
    let p' := restored B p c
    Valid (orient A B) b (R.append a) (beginFace (orient A B) c (terminalSum p') l) := by
  let c := marked b (fun _ => l)
  have pay := r.safe.restored r.signs increase
  have full : ∃ s, Complete (orient A B) s := by rw [r.family]; exact ok
  have out := pay.valid (oriented r.alt B) (r.tree.append r.pos) (r.odd.append a)
    (restore_aligned r.parity B c) (restored_sum B p c) full
  rw [restored_sum] at out
  exact out

end Realized
end FastLDMI.Numeric.Entry
