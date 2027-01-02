import NR53.LapwingRestoreResult
import NR53.FlipSelectPay
import NR53.WideLabHiddenEntry

/-! Charge an indexed load from each mask, the address lookup, xor and one write per real pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}
open Hidden
variable {I : Type*} {T₀ : I → ℝ}

theorem paid_corrected (size : I → ℕ) (u : I → Answer) (a : I → Addr) (mask : I → Mem Bool)
    (budget : Budget T₀) (le : ∀ i, (size i:ℝ) ≤ T₀ i) :
    Paid F (fun i => (size i,u i,a i,mask i))
      (fun i => corrected (size i) (u i) (a i) (mask i)) T₀ := by
  let W := ℕ × Answer × Addr × Mem Bool
  let r := fun i => (size i,u i,a i,mask i)
  have j := Fixed.var (F:=F) (X:=W × ℕ)
  have c := j.fst.snd
  have b := Fixed.var (F:=F) (X:=W)
  have y := Fixed.payTab b.fst (.bit false) ((c.fst.fst.get j.snd).xor
    (c.snd.snd.get (c.snd.fst.fst.get j.snd))) r budget le
  have v := Paid.input (F:=F) (a:=r) (T:=T₀)
  exact y.pair v.snd.fst.snd

theorem fee_lower (h : 0 < η) (u : 0 < δ) :
    (N:ℝ) ≤ entryFee δ η N 15 := by
  have a : (1:ℝ) ≤ ((η^12:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos h _)) u.le
  have b : (1:ℝ) ≤ (η:ℝ)^15 := one_le_pow₀ (Nat.one_le_cast.mpr h)
  have c : (1:ℝ) ≤ (logFactor (200*N):ℝ)^2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
  unfold entryFee
  exact (le_mul_of_one_le_right (by positivity) a).trans
    ((le_mul_of_one_le_right (by positivity) b).trans (le_mul_of_one_le_right (by positivity) c))

end NR53.Wedge.Spin.Deferred.Ledger
