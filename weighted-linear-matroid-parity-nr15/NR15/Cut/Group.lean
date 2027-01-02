import NR15.Cut.Coins

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}

variable {L : Ids}
local notation "φ" => Cut.gather n κ L

local notation "Λ" => orderTag n (Cut.gather n κ L)
local notation "Γ" => orderTag n κ


theorem split (h : Reel.Orderly n κ) (p : Mouth.Scale) (μ : Fin n → Prop) (cap : Fin n → ℕ) :
    productAt n κ (outside κ μ cap) =
      productAt n κ (light p κ μ cap) * productAt n κ (large p κ μ cap) := by
  have a := Filtered.partition (Reel.step n κ) (outside κ μ cap)
    (large p κ μ cap) (m:=κ.1)
  unfold productAt
  rw [a _ (fun _ _ e => e.1)]
  · refine congrArg (· * _) (Filtered.same fun k _ => ?_)
    simp only [large_iff,light,keep]
    simp
    tauto
  intro k b r s l t u
  apply (h.localAt k b).comm (h.localAt l (t.trans b))
  exact (h.monotone _ _ t b).resolve_left fun d =>
    s (large_iff.mpr ⟨r,(large_iff.mp u).2.trans_le (Mouth.monotone d)⟩)

theorem all (p : Mouth.Scale) (κ : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :
    keep p κ μ cap true false = outside κ μ cap := by funext k; simp [keep]

theorem paid_unit (h : Reel.Orderly n κ) (μ : Fin n → Prop) :
    IsUnit (Shoal.charged κ μ) := by
  simp only [Shoal.charged,Reel.marked,Nat.zero_add]
  exact Filtered.unit (fun i b _ => h.unit _ b)

theorem left_cancel (e : IsUnit A) (B : Matrix (Fin n) (Fin n) F) :
    A * (drive false A * B) = B := by
  rw [drive,ite_eq_right (by decide),← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp e),Matrix.one_mul]


end NR15.Cut
