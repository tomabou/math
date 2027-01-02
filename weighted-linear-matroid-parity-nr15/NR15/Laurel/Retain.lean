import NR15.Laurel.Step

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

structure Preserved (n : ℕ) [NeZero n] (x y : Refill.File F) (I : Set ℕ) : Prop where
  count : x.count = y.count
  group : ∀ b < x.count, arm n y b = arm n x b
  time : ∀ b < x.count, (y.flags b).2.2.2.1 = (x.flags b).2.2.2.1
  same : ∀ k ∈ I, Same n x y k
  price : ∀ k ∈ I, ∀ i ∈ arm n x k, x.price n k i = y.price n k i
  good : Initial y n I

theorem retain (r : Run x y σ) (f : (Refill.tag x n).Feed Δ π H σ)
    (h : Initial x n I) (u : ∀ k ∈ I, ∀ i ∈ arm n x k, i ∉ Δ)
    (w : ∀ k ∈ I, ∀ i ∈ arm n x k, σ.charge 0 i = y.table.2 i.val ∧ x.table.2 i.val = y.table.2 i.val) :
    Preserved n x y I := by
  have s : ∀ k ∈ I, Same n x y k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a
      exact step r f (h.1 k a) (r.test a h ih) (u k a) (w k a) (h.2.2 k a)
  have p (k) (d : k ∈ I) (i : Fin n) (a : i ∈ arm n x k) :
      x.price n k i = y.price n k i :=
    (r.sync (h.1 k d).le (r.test d h (fun l _ => s l)) (fun j t => (w k d j t).2)).price i a
  have g (k) (d : k < x.count) (i : Fin n) :
      Selected y n k i ↔ Selected x n k i := Set.ext_iff.mp (r.group k d) i
  refine ⟨r.count,r.group,r.time,s,p,fun k a => (h.1 k a).trans_eq r.count,?_,?_⟩
  · intro k a l d i b e
    have z := h.1 k a
    exact h.2.1 k a l d i ((g k z i).mp b) ((g l (d.trans z) i).mp e)
  intro k d
  have a := h.1 k d
  refine ⟨r.tier.wins _ (a.trans_eq r.count),?_⟩
  intro j v i b c
  have l := (g _ a i).mp b
  have t := r.fresh k a
  have e : j = pivot n y k := Fin.ext (v.symm.trans t.pin)
  have m := (g _ a j).mp (e.symm ▸ t.inside)
  rw [← p _ d _ l,← p _ d _ m,r.time k a]
  exact (h.2.2 k d).2 j ((s _ d).pin.trans v) i l (by rw [(s _ d).col];exact c)


end NR15.Laurel
