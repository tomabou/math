import NR15.Roll.Nominal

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


abbrev Marks := Mem (Bool × ℕ)

def twin (a b : Bool × ℕ) : Bool :=
  (if a.1 then b.1 else !b.1) && decide (a.2 = b.2)

theorem twin_eq (a b : Bool × ℕ) : twin a b = true ↔ a = b := by
  rcases a with ⟨_|_,_⟩ <;> rcases b with ⟨_|_,_⟩ <;> simp [twin]

def last (J : Marks) (p : Bool × ℕ) :=
  scan 0 fun t r => if twin (J t) p then t else r

def reps (q : ℕ) (J : Marks) := tab 0 q fun i => last J (J i) q

theorem last_spec (p : Bool × ℕ) (h : ∃ i < q₁, J₁ i = p) :
    last J₁ p q₁ < q₁ ∧ J₁ (last J₁ p q₁) = p := by
  induction q₁ with
  | zero => simp at h
  | succ q ih =>
    rw [last,scan]
    by_cases z : J₁ q = p
    · rw [ite_eq_left ((twin_eq ..).mpr z)]
      exact ⟨q.lt_succ_self,z⟩
    rw [ite_eq_right (mt (twin_eq ..).mp z)]
    obtain ⟨i,b,e⟩ := h
    obtain ⟨v,p⟩ := ih ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ b) (by rintro rfl; contradiction),e⟩
    exact ⟨v.trans q.lt_succ_self,p⟩

structure Grouped (q : ℕ) (J : Marks) (r : Mem ℕ) : Prop where
  within : ∀ t < q, r t < q
  same : ∀ t < q, J (r t) = J t
  compact : ∀ i < q, ∀ j < q, J i = J j → r i = r j

theorem grouped (q : ℕ) (J : Marks) : Grouped q J (reps q J) := by
  constructor
  · intro t v
    rw [reps,tab_in _ _ v]
    exact (last_spec (J t) ⟨_,v,rfl⟩).1
  · intro t v
    rw [reps,tab_in _ _ v]
    exact (last_spec (J t) ⟨_,v,rfl⟩).2
  intro i a j b e
  rw [reps,tab_in _ _ a,tab_in _ _ b,e]

theorem Grouped.idem (y : Grouped q₁ J₁ R₁) (t) (e : t < q₁) :
    R₁ (R₁ t) = R₁ t := y.compact _ (y.within t e) _ e (y.same _ e)


end NR53.Wedge.Spin.Deferred.Nested.Returning
