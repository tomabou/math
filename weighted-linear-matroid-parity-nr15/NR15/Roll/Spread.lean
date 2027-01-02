import NR15.Roll.Support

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


variable {a₂' : Spin.Structure (Fin n)} {tag₀ : Spin.Archive F (Fin n)} {o t : ℕ}

theorem together (v : Columns.Carries tag₀ o c) (y : c.Site l a₂')
    (a : o ≤ t) (z : t < o+c.nodes) (i j : Fin n) (e : i ∈ a₂'.zone)
    (u : j ∈ a₂'.zone) (q : tag₀.zone t i) : tag₀.zone t j := by
  induction c generalizing o with
  | real => exact False.elim y
  | cut => simp [Upper.nodes] at z;omega
  | merge c d h k =>
    rw [Upper.nodes,← Nat.add_assoc] at z
    obtain ⟨f,g,r⟩ := v.pieces
    rcases lt_or_ge t (o+c.nodes) with p|p
    · rcases y with y|y
      · exact h f y a p
      exact (Set.disjoint_left.mp r (f.span.inside _ a p _ q) (y.zone e)).elim
    rcases y with y|y
    · exact (Set.disjoint_left.mp r (y.zone e) (g.span.inside _ p z _ q)).elim
    exact k g y p z
  | rise m c h =>
    rw [Upper.nodes,← Nat.add_assoc] at z
    have s : c.Site l a₂' := y
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ z) with h₁|h₁
    · rw [h₁]
      exact (v.down.2.2 _).mpr (s.zone u)
    exact h v.down.1 s a h₁

def atom (n : ℕ) (Y : Grid F) (i : ℕ) : Module.Dual F (Fin n → F) where
  toFun v := (fun j : Fin n => Y i j.val) ⬝ᵥ v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem atom_ok (n : ℕ) (Y : Grid F) (i : ℕ) : Pull.Represents Y i (atom n Y i) := by
  intro j
  exact (dot_axis (fun j : Fin n => Y i j.val) j).symm

variable {q₁ : ℕ} {Y₁ : Grid F}
theorem silence (h : Closing d₀ emb B D k σ H)
    (v : Saved B θ π₀ Γ U O) (y : CutList l₀) (a : j₀ ∈ B.area g)
    (p : t < q₁) (z : ∀ i ∈ B.area g, Y₁ t i.val = 0) :
    Pull.before d₀ q₁ Y₁ t j₀.val = 0 := by
  have e := Pull.before_ok h y (atom_ok n Y₁ t) p (original n j₀)
  refine e.trans ?_
  have u := restricted h v l₀ a
  change (fun i : Fin n => Y₁ t i.val) ⬝ᵥ
    (Crop.take F emb (Crop.take F (original n) ((Pull.firstThree B D l₀).transfer
        (axis F (original n j₀))))) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases f : i ∈ B.area g
  · simp only [z i f,zero_mul]
  rw [u _ f,mul_zero]


end NR53.Wedge.Spin.Deferred.Nested.Returning
