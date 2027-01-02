import NR15.Roll.Labels
import NR15.Roll.Representative
import NR15.Roll.Transform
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
open Contacts.Remap Repair.Actual


def earlier (n : ℕ) (κ : Replace.Packet F) (q : ℕ) (J : Marks) (R : Mem ℕ) (i : Fin n) :=
  (range q).filter fun j => R j = j ∧ (J j).1 = true ∧ i ∈ Old.area n κ (J j).2

def singlePin (q : ℕ) (J : Marks) (R : Mem ℕ) (i : ℕ) :=
  (range q).filter fun j => R j = j ∧ J j = (false,i)

def enabled (B : Base V n) (D : V → Act F n) (κ : Replace.Packet F)
    (q : ℕ) (J : Marks) (R : Mem ℕ) (i : Fin n) :=
  if h : ∃ g, i ∈ B.area g then
    earlier n κ q J R (B.axis h.choose) ∪ singlePin q J R (D h.choose).pin.val
  else range q

local notation "can" => enabled B D κ q₁ J₁ R₁

theorem enabled_at (a : j₀ ∈ B.area g) :
    (can) j₀ = earlier n κ q₁ J₁ R₁ (B.axis g) ∪ singlePin q₁ J₁ R₁ (D g).pin.val := by
  have h : ∃ g, j₀ ∈ B.area g := ⟨g,a⟩
  have e : h.choose = g := by
    by_contra r
    exact Set.disjoint_left.mp (B.apart _ _ r) h.choose_spec a
  rw [enabled,dite_eq_left h]
  simp only [e]

variable {t₀ : ℕ}
theorem capacity (v : Labels B D κ q₁ J₁ Y₁) (d : Grouped q₁ J₁ R₁)
    (e : ((range κ.1).filter (fun k => B.axis g ∈ Old.area n κ k)).card ≤ t₀)
    (a : j₀ ∈ B.area g) : ((can) j₀).card ≤ t₀+1 := by
  rw [enabled_at a]
  refine (card_union_le ..).trans (Nat.add_le_add (le_trans ?_ e) ?_)
  · apply card_le_card_of_injOn (fun t => (J₁ t).2)
    · intro t h
      obtain ⟨x,_,p,y⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (v.high _ (mem_range.mp x) p),y⟩
    intro i c j f u
    obtain ⟨x,z,p,_⟩ := mem_filter.mp c
    obtain ⟨y,w,r,_⟩ := mem_filter.mp f
    exact z.symm.trans ((d.compact _ (mem_range.mp x) _ (mem_range.mp y)
      (Prod.ext (p.trans r.symm) u)).trans w)
  apply Finset.card_le_one.mpr
  intro i c j f
  obtain ⟨x,z,p⟩ := mem_filter.mp c
  obtain ⟨y,w,r⟩ := mem_filter.mp f
  exact z.symm.trans ((d.compact _ (mem_range.mp x) _ (mem_range.mp y)
    (p.trans r.symm)).trans w)

theorem fenced (v : Labels B D κ q₁ J₁ Y₁) (d : Grouped q₁ J₁ R₁)
    (h : Synced emb B D c ρ π χ)
    (e : ∀ i ∈ c.hidden, ((range κ.1).filter (fun k => i ∈ Old.area n κ k)).card ≤ t₀)
    (p : ∀ k < ω.1, ∃ g, Old.area n ω k ⊆ B.area g) :
    NR15.Scatter.Fence ω (can) (t₀+1) := by
  intro k r i a j b
  obtain ⟨g,z⟩ := p k r
  have y := (h.hidden (B.axis g)).mpr ⟨g,B.mem g⟩
  refine ⟨?_,capacity v d (e _ y) (z a)⟩
  rw [enabled_at (z a),enabled_at (z b)]


end NR53.Wedge.Spin.Deferred.Nested.Returning
