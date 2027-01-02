import NR15.Flag.RefitSlabPaid
import NR15.Tier.XyPaired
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


def funded (n d H R : ℕ) (z y : Cabinet F) (V : Grid F) (p : Mem ℕ) (a : Mem Bool) :=
  (((n,d),H,R),(Uncut.thin z,Uncut.thin y,z),V,p,a)

def supplied (n d H R : ℕ) [NeZero n] (z y : Cabinet F) (V : Grid F) (p : Mem ℕ) (a : Mem Bool) :=
  Refit.result n d H R (input n d z) y z V p a

variable {zz yy : ι → Cabinet F} {P'₁ h' t' T' : ι → ℕ}
    (sc : ∀ i, Rail.Scale (n₀ i) (d₀ i) (P'₁ i) (N₀ i) (H₁ i) (R₁ i) (h' i) (t' i) (T' i))
    (pr : ∀ i, PrintedBook (n₀ i) (d₀ i) (zz i))
    (fs : ∀ i, Founded (n₀ i) (d₀ i) (N₀ i) (H₁ i) (R₁ i) (h' i) (t' i) (T' i) (zz i))
    (af : ∀ i, Refit.Allowed (n₀ i) (d₀ i) (N₀ i) (H₁ i) (R₁ i)
      (Rail.finish (h' i) (t' i) (T' i)) (input (n₀ i) (d₀ i) (zz i)) (yy i) (zz i))

include sc pr fs af


set_option maxHeartbeats 1250000 in
theorem post (dt : 0 < δ) (v : ι → Grid F) (p : ι → Mem ℕ) (a : ι → Mem Bool) :
    Paid F (fun i => funded (n₀ i) (d₀ i) (H₁ i) (R₁ i) (zz i) (yy i) (v i) (p i) (a i))
      (fun i => supplied (n₀ i) (d₀ i) (H₁ i) (R₁ i) (zz i) (yy i) (v i) (p i) (a i))
      (fun i => Refit.expense δ (N₀ i) (H₁ i) (R₁ i)) := by
  let S := fun i => (fs i).pay (sc i)
  let J := fun i => funded (n₀ i) (d₀ i) (H₁ i) (R₁ i) (zz i) (yy i) (v i) (p i) (a i)
  let U := fun i => Release.time (N₀ i) (H₁ i)
  let E := fun i => Refit.expense δ (N₀ i) (H₁ i) (R₁ i)
  have c := fun i => (S i).source
  have b : Budget U := fun i => (S i).size.one
  have k := Observed.paid_trim c b (fun i => (S i).size.reader (c i))
    (fun i => (S i).size.linear) (fun i => (S i).size.packed (c i))
  have h := Paid.input (F:=F) (a:=J) (T:=E)
  have scp := h.snd.fst.fst.pair h.fst.snd
  have w := fun i => (Refit.cost dt (af i)).1
  have g := (scp.seq ((Refit.paid_scatter dt S).mono w)).fst.fst
  have u := h.snd.fst.fst.seq (k.mono (fun i => ((S i).local_time dt).trans (w i)))
  have l : Paid F J (fun i => logbook (zz i)) E := by
    refine (u.fst.fst.pair (u.fst.snd.fst.pair g.fst.snd.snd)).congr ?_
    intro i
    change ((Observed.stack (n₀ i) (zz i)).1.1,
      (Observed.stack (n₀ i) (zz i)).1.2.1,(Release.report (n₀ i) (d₀ i) (zz i)).1.2.2) = _
    rw [no_trim (fs i).seen (fs i).wide,← pr i]
  have y := (h.fst.pair (((l.pair g.snd).pair h.snd.snd.fst).pair
    (h.snd.fst.snd.pair h.snd.snd.snd)))
  exact y.seq (Refit.paid_slab dt af v p a)

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
