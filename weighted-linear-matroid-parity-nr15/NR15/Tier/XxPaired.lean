import NR15.Tier.XwPaired
import NR15.Root.MdGuided
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ' r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Observed
variable {δ tax : ℝ}

variable {ι : Type*} {u : ι → Review.Data F} {n₀ d₀ N₀ H₁ b₀' W₁ k₀ q₀ q₁' R₁ delay : ι → ℕ}
    {T₁ : ι → ℝ} [∀ i, NeZero (n₀ i)]
    {Y : Type} {inputData : ι → Y} {v₁ : ι → Grid F} {x₂ : ι → Pencil F}
    {a₂ : ι → Mem Bool} {p₂' : ι → Mem ℕ}
variable (ok : ∀ i, Runnable (n₀ i) (d₀ i) (N₀ i) (H₁ i) (b₀' i) (W₁ i) (k₀ i)
    (q₀ i) (q₁' i) solver (u i))
    (r : ∀ i, Visit δ (n₀ i) (d₀ i) (N₀ i) (H₁ i) (b₀' i) (W₁ i) (k₀ i)
      (q₀ i) (q₁' i) (R₁ i) (T₁ i) (delay i))


def engine (solver : Sparse.Input F → Sparse.Stage F) (n d H R b : ℕ) (x : Pencil F)
    (buf : Buffer F) (V : Grid F) :=
  let m := active n x.cabinet buf
  planted solver n d H R x (command n d b x.cabinet buf) m (tickets n m buf) V

def startEngine (n d H R b : ℕ) (x : Pencil F) (buf : Buffer F) (V : Grid F) :=
  (((n,d),(H,R,b)),x,Uncut.thin x.cabinet,buf,V)

variable {buf₀ : ι → Buffer F}
variable (ad : ∀ i, Enterable (n₀ i) (d₀ i) (N₀ i) (H₁ i) (b₀' i) (x₂ i).cabinet (buf₀ i))
    (load : ∀ i, (Bar.charge (36*N₀ i) (6*H₁ i) 0:ℝ) ≤ T₁ i)
    (can : ∀ i, Runnable (n₀ i) (d₀ i) (N₀ i) (H₁ i) (b₀' i) (W₁ i) (k₀ i)
      (q₀ i) (q₁' i) solver (command (n₀ i) (d₀ i) (b₀' i) (x₂ i).cabinet (buf₀ i)))

include r ad load can

set_option maxHeartbeats 1400000 in
theorem run_engine (hg : HotSolves solver) (dt : 0 < δ)
    (v₁ : ι → Grid F) :
    Paced F (fun i => startEngine (n₀ i) (d₀ i) (H₁ i) (R₁ i) (b₀' i) (x₂ i) (buf₀ i) (v₁ i))
      (fun i => Shadow.state (engine solver (n₀ i) (d₀ i) (H₁ i) (R₁ i) (b₀' i)
        (x₂ i) (buf₀ i) (v₁ i))) T₁ delay := by
  let a := fun i => startEngine (n₀ i) (d₀ i) (H₁ i) (R₁ i) (b₀' i) (x₂ i) (buf₀ i) (v₁ i)
  have y := Paid.input (F:=F) (a:=a) (T:=T₁)
  have z := y.snd.fst.thenFixed (show Fixed F (fun x : Pencil F => x.cabinet) by circuit)
    (visitBudget r)
  have n := y.fst.fst.fst
  have d := y.fst.fst.snd
  have b := y.fst.snd.snd.snd
  have g := y.snd.snd.snd.fst
  have v := pay_prepared r n d b z g
  have p := pay_command r ad load n d b z g
  exact paid_planted can r hg dt n p d y.fst.snd.fst y.fst.snd.snd.fst y.snd.fst
    v.snd.fst.snd v.snd.snd.snd.fst y.snd.snd.fst y.snd.snd.snd.snd

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
