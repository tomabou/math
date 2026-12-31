import NR53.DrainAll
import NR53.SlimGauge

/-! Each stored cluster living entirely on the column side consists of a single original pair. The invariant depends only on actual addresses in the stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}

def binary (γ : Fin n → Bool) (L : Set (Fin n)) :=
  (∀ i ∈ L, γ i = false) → ∃ u v, ∀ i ∈ L, i = u ∨ i = v

def childAt (h : Fin n → Pile F) (L : Set (Fin n)) (j : Fin n) :=
  {i | i ∈ L ∧ (Pile.top (h i)).2.1 = j.val}

inductive ThinPile (γ : Fin n → Bool) : (Fin n → Pile F) → Set (Fin n) → Prop
  | leaf {h : Fin n → Pile F} {L : Set (Fin n)}
      (size : binary γ L) (v : ∀ i ∈ L, (h i).2.1 = 0) : ThinPile γ h L
  | node {h : Fin n → Pile F} {L : Set (Fin n)}
      (size : binary γ L) (v : ∀ i ∈ L, 0 < (h i).2.1)
      (below : ∀ j, (childAt h L j).Nonempty →
        ThinPile γ (fun i => Pile.pop (h i)) (childAt h L j)) :
      ThinPile γ h L

namespace ThinPile

theorem small (t : ThinPile γ h L) : binary γ L := by cases t <;> assumption

theorem down (t : ThinPile γ h L) (w : (childAt h L j).Nonempty)
    (a : ∀ i ∈ L, 0 < (h i).2.1) : ThinPile γ (fun i => Pile.pop (h i)) (childAt h L j) := by
  cases t with
  | node _ _ y => exact y j w
  | leaf _ z =>
    obtain ⟨i,l,_⟩ := w
    exact ((a i l).ne (z i l).symm).elim

theorem change (t : ThinPile γ h L)
    (w : ∀ i ∈ L, (h i).2 = (h' i).2 ∨ Pile.Same (h i) (h' i)) :
    ThinPile γ h' L := by
  induction t generalizing h' with
  | leaf s v =>
    exact .leaf s (fun i t => by
      have b := w i t
      exact ((b.elim (congrArg Prod.fst) Pile.Same.height)).symm.trans (v i t))
  | @node h L s v _ ih =>
    have d (i) (e : i ∈ L) : (h i).2.1 = (h' i).2.1 :=
      (w i e).elim (congrArg Prod.fst) Pile.Same.height
    refine .node s (fun i t => (v i t).trans_eq (d i t)) ?_
    intro j r
    have l : childAt h' L j = childAt h L j := by
      ext i
      refine and_congr_right fun e => ?_
      have g : Pile.top (h i) = Pile.top (h' i) := by
        rcases w i e with f|f
        · simp [Pile.top,f]
        · exact f.last (v _ e)
      rw [g]
    rw [l] at r ⊢
    refine ih j r ?_
    intro i t
    rcases w i t.1 with f|f
    · exact .inl (by simp [Pile.pop,f])
    · exact .inr (f.prev (v i t.1))

end ThinPile

def ExactSize (R : Hubs D H) (h : Fin n → Pile F) (γ : Fin n → Bool) :=
  ∀ k, ThinPile γ h {i | R.ofAxis i = k}

theorem ExactSize.slim (a : ExactSize R h γ) : Slim R γ := fun k => (a k).small

theorem thin_start (a : Function.Injective R.tag) (v : ∀ i, (h i).2.1 = 0) :
    ExactSize R h γ :=
  fun k => ThinPile.leaf (slim_binary a γ k) (fun i _ => v i)

end NR53.Phys
