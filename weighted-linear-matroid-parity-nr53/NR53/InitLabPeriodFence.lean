import NR53.BandsWalk

/-! A fence records the first untouched branch on every descending path. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Module Skew Skew.Hubs Front Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [Fintype U] [DecidableEq F] {x y : Cabinet F}
variable {μ ρ : Fin n → ℕ} {σ : Fin n → Set (Fin n) → Prop}
open scoped Classical

inductive Fenced (μ : Fin n → ℕ) (σ : Fin n → Set (Fin n) → Prop) :
    (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | stop {h : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n}
      (atMark : ∀ i ∈ L, μ i = (h i).2.1) (recorded : σ j L) : Fenced μ σ h L j
  | more {h : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n}
      (above : ∀ i ∈ L, μ i < (h i).2.1)
      (below : ∀ k, (childAt h L k).Nonempty → Fenced μ σ (lower h) (childAt h L k) k) :
      Fenced μ σ h L j

theorem Fenced.sealed (t : Fenced μ σ h L j) (e : i ∈ L) :
    μ i ≤ (h i).2.1 := by
  cases t with
  | stop w => exact (w i e).le
  | more w => exact (w i e).le

theorem Fenced.change (t : Fenced μ σ h L j)
    (w : ∀ i ∈ L, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i)) :
    Fenced μ σ h' L j := by
  induction t generalizing h' with
  | stop m s =>
    exact .stop (fun i t => (m i t).trans
      ((w i t).elim (congrArg Prod.fst) Pile.Same.height)) s
  | @more h L j v _ ih =>
    have top (i) (e : i ∈ L) : Pile.top (h i) = Pile.top (h' i) := by
      rcases w i e with f|f
      · simp [Pile.top,f]
      · exact f.last (Nat.zero_le _ |>.trans_lt (v _ e))
    have l (k) : childAt h' L k = childAt h L k := by
      ext i
      refine and_congr_right fun e => ?_
      rw [top i e]
    refine .more (fun i t => (v i t).trans_eq
      ((w i t).elim (congrArg Prod.fst) Pile.Same.height)) ?_
    intro k y
    rw [l] at y ⊢
    refine ih k y ?_
    intro i t
    rcases w i t.1 with f|f
    · exact .inl (by simp [lower,Pile.pop,f])
    · exact .inr (f.prev (Nat.zero_le _ |>.trans_lt (v i t.1)))

def Protected (R : Hubs D H) (h : Fin n → Pile F) (μ : Fin n → ℕ)
    (σ : Fin n → Set (Fin n) → Prop) :=
  ∀ k, Fenced μ σ h {i | R.ofAxis i = k} (R.hub k)

end NR53.Branched.Rescan.Period
