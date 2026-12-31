import NR53.InitLabPeriodStack
import NR53.PeelCosts
import NR53.WideLabUpperWaveReady

/-! The two sparse coefficients computed per axis suffice for every contact of the updated alternating form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
   {α₀ : ℕ} {r : Fin n → Bool}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : (Mem ℕ × Mem Bool) × Mem Bool × Mem Bool}
  {Δ : Set (Fin n)} {singles : List (Fin n)} {H N d : ℕ}

theorem by_pair_at (μ : Fin n → Fin n) (q : Fin n → F × F)
    (C : Matrix (Fin n) (Fin n) F) :
    pairsAt μ C q = Repair.transport (byPair μ q) C := by
  have lift (i : Fin n) (x : Fin n → F) :
      byPair μ q i ⬝ᵥ x = (q i).1 * x i + (q i).2 * x (μ i) := by
    change ((q i).1 • axis F i + (q i).2 • axis F (μ i)) ⬝ᵥ x = _
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,axis,single_dotProduct,one_mul]
  ext i j
  have e (k : Fin n) : (C * (byPair μ q)ᵀ) k j =
      (q j).1 * C k j + (q j).2 * C k (μ j) :=
    (dotProduct_comm (C k) (byPair μ q j)).trans (lift j (C k))
  rw [Repair.transport,Matrix.mul_assoc]
  change _ = byPair μ q i ⬝ᵥ (fun k => (C * (byPair μ q)ᵀ) k j)
  rw [lift,e,e,pairsAt,Matrix.of_apply,termTwo]
  ring

theorem Shorn.projected (b : Shorn w c a μ π p s L A C D z R X P A₀)
    (t : Flip.Encodes board C r) (v : Alt D) (y : ∀ i, r (μ i) = r i) :
    Flip.Encodes (Reduce.Peel.output board R.2.1)
      (Spin.physical (forestForm (matrixForm v) A₀)) r := by
  rw [b.stored v]
  have ok : Reduce.Peel.Good μ (fun i : Fin n => (R.2.1 i.val).2) R.2.1 :=
    fun i => ⟨rfl,b.valid i⟩
  exact ok.result t (by_pair_at ..) (Repair.transport_alt _ t.alt) y

/-! The old board is replaced by its row projection while labels and virtual flags keep their addresses. -/
abbrev WaveFlags := (Mem ℕ × Mem Bool) × Mem Bool × Mem Bool

def waveAt (n : ℕ) (board : Flip.Board F) (R : Reduce.Peel.State F)
    (flags : WaveFlags) : Wave F :=
  ((((n,(Reduce.Peel.output board R.2.1).2),R.2.2),R.1),flags)

end NR53.Branched.Rescan.Period
