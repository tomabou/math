import NR53.FoldShear
import NR53.FoldSemantics

/-! A witness for a list of stored operations. Merges here have two inhabited sides. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

inductive Ledger :
    List (Slip F I) → Structure I → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | void {π p s : I → ℤ} : Ledger [] .void π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {i j : I} {π p s : I → ℤ} (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k)
      (odd : ∀ i, s i % 2 = 1) :
      Ledger [] (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | merge {xs ys : List (Slip F I)} {α β : Structure I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Ledger xs α π p s P₀ A₀) (v : Ledger ys β π p s P₁ A₁)
      (e : Disjoint α.zone β.zone) (a : α.zone.Nonempty) (b : β.zone.Nonempty) :
      Ledger (ys++xs) (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {xs : List (Slip F I)} {α : Structure I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op} {l : ℤ} {j : I} {v : I → F} {h : v j = 1}
      {A : Form F (I → F)}
      (child : Ledger xs α π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ α.zone, v i = 0)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
      Ledger (⟨α.zone,j,p j,l,v⟩::xs) (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {xs : List (Slip F I)} {α : Structure I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Ledger xs α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
      Ledger xs α π' q t P₀ A₀

theorem Ledger.clean (m : Ledger xs α π p s P₀ A₀) : Clean false α π p s P₀ A₀ := by
  induction m with
  | void => exact .void
  | pair d e a => exact .pair d e a
  | merge _ _ e _ _ a b => exact .merge a b e
  | raise _ z d e u f c g x a => exact .raise a z d e u f c g (by simp) x
  | adjust _ d e a => exact .adjust a d e

theorem Ledger.length (m : Ledger xs α π p s P₀ A₀) : xs.length = α.nodes := by
  induction m with
  | void | pair => rfl
  | merge _ _ _ _ _ a b => simp only [List.length_append,a,b,Structure.nodes,add_comm]
  | raise _ _ _ _ _ _ _ _ _ a => simp only [List.length_cons,a,Structure.nodes]
  | adjust _ _ _ a => exact a

theorem Ledger.under (m : Ledger xs α π p s P₀ A₀) : Under α.zone xs := by
  induction m with
  | void | pair => simp [Under]
  | merge _ _ _ _ _ a b =>
    intro c z
    rcases List.mem_append.mp z with e|e
    · exact ⟨(b _ e).1,(b _ e).2.trans Set.subset_union_right⟩
    exact ⟨(a _ e).1,(a _ e).2.trans Set.subset_union_left⟩
  | raise _ _ h _ _ _ _ _ _ a =>
    intro c z
    rcases List.mem_cons.mp z with rfl|t
    · exact ⟨h,Set.Subset.refl _⟩
    exact a _ t
  | adjust _ _ _ a => exact a

theorem Ledger.absent (m : Ledger xs α π p s P₀ A₀) (e : ¬α.zone.Nonempty) :
    α = .void ∧ xs = [] ∧ A₀ = LinearEquiv.refl _ _ ∧ P₀ = neutral F I := by
  induction m with
  | void => exact ⟨rfl,rfl,rfl,rfl⟩
  | @pair i j => exact (e ⟨j,by simp [Structure.zone]⟩).elim
  | merge _ _ _ b _ _ _ => exact (e (b.mono Set.subset_union_left)).elim
  | raise _ _ h => exact (e ⟨_,h⟩).elim
  | adjust _ _ _ a => exact a e

omit [Fintype I] [DecidableEq I] [Field F] in
theorem strict_both (m : Under L xs) (n : Under J ys)
    (d : Disjoint L J) (g : L.Nonempty) (h : J.Nonempty)
    (b : a ∈ ys ++ xs) (q : a.domain = L ∪ J) : False := by
  obtain ⟨i,u⟩ := g
  obtain ⟨j,v⟩ := h
  rcases List.mem_append.mp b with k|k
  · exact Set.disjoint_left.mp d u ((n _ k).2 (q.symm ▸ Set.mem_union_left J u))
  exact Set.disjoint_left.mp d ((m _ k).2 (q.symm ▸ Set.mem_union_right L v)) v

theorem Ledger.spans (m : Ledger xs α π p s P₀ A₀) (b : a ∈ xs) (q : a.domain = α.zone) :
    ∀ i k, i ∈ α.zone → k ∈ α.zone → α.together i k := by
  induction m with
  | void | pair => simp at b
  | merge f g d u v _ _ => exact (strict_both f.under g.under d u v b q).elim
  | raise => exact fun _ _ i k => ⟨i,k⟩
  | adjust _ _ _ a => exact a b q
end Fold
end Spin
end NR53.Wedge
