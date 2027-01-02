import NR15.Roll.Entry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}

variable {q₁ e₁ t t' w₁ w₂ : ℕ} {Y₁ : Grid F} {d₂ : Postorder.Split.Table}
  {J₁ : Mem (Bool × ℕ)} {R₁ : Mem ℕ} {tag₀ : Spin.Archive F (Fin n)}
open Contacts.Remap
open Repair.Actual
open NR15.Root.Shell
variable {N₂ H₂ a₃ h₂ M₂ j₂ : ℕ} {p₃ : Mem ℕ} {D₂ : Postorder.Split.Table}


theorem Labels.restore (v : Labels B D κ q₁ J₁ Y₁)
    (d : Grouped q₁ J₁ R₁) (z : Closing d₀ emb B D k σ H) (p : CutList l₀)
    (e : t < q₁) (i : Fin n) :
    insert q₁ n R₁ (Pull.before d₀ q₁ Y₁) i.val (R₁ t) = Pull.before d₀ q₁ Y₁ t i.val := by
  have r := d.within _ e
  rw [insert,rectangle_in _ i.isLt r,ite_eq_left (d.idem _ e)]
  have h : Pull.Represents Y₁ (R₁ t) (atom n Y₁ t) := by
    intro j
    rw [v.row _ r,d.same _ e,← v.row _ e]
    exact atom_ok n Y₁ t j
  exact (Pull.before_ok z p h r (original n i)).trans
    (Pull.before_ok z p (atom_ok n Y₁ t) e (original n i)).symm

theorem Labels.complete [NeZero n] (v : Labels B D κ q₁ J₁ Y₁)
    (d : Grouped q₁ J₁ R₁) (z : Closing d₀ emb B D k σ H) (p : CutList l₀)
    (h : Permit n N₂ H₂ a₃ h₂ M₂ ω D₂ p₃ j)
    (u : 4*a₃+14 ≤ H₂) (c : q₁ ≤ 64*n) (r : q₁ ≤ H₂*H₂) :
    expose q₁ n R₁ (Pull.before d₀ q₁ Y₁)
      (transform n N₂ H₂ a₃ h₂ M₂ q₁ ω D₂ p₃ j (insert q₁ n R₁ (Pull.before d₀ q₁ Y₁))) =
    nominal d₀ (NR15.Filtered.chain (NR15.Reel.step n ω) (fun _ => True) ω.1) q₁ Y₁ := by
  unfold expose nominal graft
  refine rectangle_congr ?_
  intro t k e u₁
  by_cases y : k < n
  · rw [ite_eq_left y,ite_eq_left y,dense,dite_eq_left y]
    let W := Pull.before d₀ q₁ Y₁
    have g := congrFun (h.result (V₁:=insert q₁ n R₁ W) u c r (R₁ t) (d.within _ e)) ⟨k,y⟩
    have f : NR15.Root.Shell.column n (insert q₁ n R₁ W) (R₁ t) = fun i : Fin n => W t i.val :=
      funext (v.restore d z p e)
    rw [f] at g
    exact g
  rw [ite_eq_right y,ite_eq_right y]


end NR53.Wedge.Spin.Deferred.Nested.Returning
