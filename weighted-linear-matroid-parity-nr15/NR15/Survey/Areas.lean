import NR15.Survey.Mapping

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}


def extant (f : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  (range f.1).filter (outside f μ cap)

def parts (f : Replace.Packet F) (E : Finset ℕ) (i : Fin n) :=
  E.filter (fun k => i ∈ Old.area n f k)

theorem part (h : k ∈ parts f (extant f μ cap) i) :
    k < U ∧ outside f μ cap k ∧ i ∈ P k := by
  simpa [parts,extant,and_assoc] using h

theorem part_bound (m : Uniform f cap) (h : k ∈ parts f (extant f μ cap) i) :
    cap i < count f i k + 3 := by
  obtain ⟨v,u,a⟩ := part h
  exact lt_of_not_ge (fun e => u.1 (m v i a e))

theorem double_sum (scale : Mouth.Scale) (f : Replace.Packet F) (E : Finset ℕ) (t : ℕ → ℕ) :
    ∑ k ∈ E, Mouth.mass scale (Old.area n f k) * t k =
    Volume.weigh scale (fun i : Fin n => ∑ k ∈ parts f E i, t k) := by
  rw [Volume.weigh]
  simp only [parts,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro k z
  rw [Mouth.mass,sum_mul,← sum_filter]
  congr 1
  ext; simp

theorem card_cap (f : Replace.Packet F) (E : Finset ℕ) (i : Fin n)
    (z : ∀ k ∈ E, i ∈ Old.area n f k)
    (b : ∀ k ∈ E, cap i < count f i k + 3) (w : ∀ k ∈ E, count f i k < a) :
    E.card ≤ a - cap i + 2 := by
  have r : E.card ≤ (range (a-cap i+2)).card := by
    apply card_le_card_of_injOn (fun k => a - (count f i k + 1))
    · intro k h
      have := b k h
      have := w k h
      exact mem_range.mpr (by dsimp only; omega)
    intro k hk l hl e
    have := w k hk
    have := w l hl
    dsimp only at e
    exact unique (z k hk) (z l hl) (by omega)
  rwa [card_range] at r


end NR15.Root.High.Logbook
