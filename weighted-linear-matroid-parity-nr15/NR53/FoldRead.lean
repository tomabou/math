import NR53.FoldLedger
import NR53.RouteKnown

/-! From an annotated forest back to a physical packet. -/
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
variable {κ : Archive F I}

structure Has (κ : Archive F I) (o : ℕ) (a : Slip F I) : Prop where
  valid : o < κ.count
  area : ∀ i, κ.zone o i ↔ i ∈ a.domain
  time : (κ.flags o).2.2.2.1 = a.width
  base : (κ.flags o).2.2.1 = a.bottom
  pin : (κ.flags o).1 = (κ.axes a.center).val
  row : κ.col o = a.values

omit [Fintype I] [DecidableEq I] in
theorem has_iff :
    Has κ o ⟨L,j,p j,l,v⟩ ↔ κ.Known o L π p s l j v A₀ :=
  ⟨fun m => ⟨m.valid,m.area,m.time,m.base,m.pin,m.row⟩,
    fun m => ⟨m.valid,m.area,m.time,m.base,m.pin,m.row⟩⟩

def Read (κ : Archive F I) (o : ℕ) : List (Slip F I) → Prop
  | [] => True
  | a :: xs => Has κ (o+xs.length) a ∧ Read κ o xs

omit [Fintype I] [DecidableEq I] in
theorem read_append :
    Read κ o (ys++xs) ↔ Read κ (o+xs.length) ys ∧ Read κ o xs := by
  induction ys with
  | nil => simp [Read]
  | cons a ys ih =>
    simp only [List.cons_append,Read,List.length_append,ih,and_assoc]
    rw [Nat.add_right_comm,add_assoc]

theorem Ledger.kept (m : Ledger xs α π p s P₀ A₀) (e : Read κ o xs) :
    Kept κ.Known false o α π p s P₀ A₀ := by
  induction m generalizing o with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge g _ d _ _ x y =>
    rw [read_append,g.length] at e
    exact .merge (x e.2) (y e.1) d
  | raise g p h u a f c s m x =>
    rw [Read,g.length] at e
    exact .raise (x e.2) p h u a f c s (by simp) m (has_iff.mp e.1)
  | adjust _ u h x => exact .adjust (x e) u h
end Fold
end Spin
end NR53.Wedge
