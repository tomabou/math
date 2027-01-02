import NR15.Tier.AyStorm
import NR15.Flag.MatchingRetie
import NR15.Flag.RTEcho
import NR15.Flag.RRTransfer
import NR15.Flag.RRSuffices
import NR15.Flag.RTCrowded
import NR15.Tier.ZaEcho
import NR15.Flag.RatesBase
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

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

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


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}



variable {L₁ : ℕ}

variable {ε : ℝ}

set_option maxHeartbeats 2400000 in
theorem carried (ex : NR15.Exception.Solver.{ug} F)
    (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (u : Received task s c τ d N H b₁ t₀ T z₀.old z W₀ K (topForm O A₀))
    (r : Arrival z T (initial n z K) τ.root (topForm O A₀) x₁ V C M)
    (s₁ : JoinedAt n d b W solver (command n d b x₁.cabinet buf) c τ
      (localPeer ((Branched.layout task).restrict s) c)
      x₁.cabinet (active n x₁.cabinet buf) X C M G D a₁ α β P E E₁ B p q O₁ M')
    (root₀ : τ.root = completed f task) (fall : Fallen n z T x₁.cabinet δ)
    (l : MiddleLayer n d N H b W c τ (localPeer ((Branched.layout task).restrict s) c)
      x₁.cabinet X C M buf)
    (b₂ : b < b₁) (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n)
    (ok : Runnable n d N H b W k Q₁ Q₂ solver (command n d b x₁.cabinet buf)) :
    let a₁ := engine ex solver n d H (6*T) b x₁ buf V
    let y := (retrace T x₁.saved (6*T) a₁).1
    PayIn c (completed f task) τ.base (leafPrice n y) ∧
    (∀ i ∉ c.zone, leafPrice n y i = τ.base i) := by
  let w := command n d b x₁.cabinet buf
  let m := active n x₁.cabinet buf
  let z' := replanted solver w n (6*T) x₁ m (tickets n m buf)
  have r₀ : Rect z' (refresh ex solver w n d H V) (transport D C) :=
    JoinedAt.rect s₁ ex ok.former ok.later iss hs r.data
      (R:=6*T) (labels:=tickets n m buf) (U:=shiftedTrials solver w n (6*T) x₁.trials) rfl
  have r₁ : Rows (Pencil.vectors n x₁) (6*T) D z' :=
    rows_shifted (s₁.probe (tape_size n d b x₁.cabinet buf) iss hs)
  have t := s₁.restoration l.names r₀ (show z' = replant solver w n x₁.cabinet m
    (tickets n m buf) (6*T) (shiftedTrials solver w n (6*T) x₁.trials) from rfl)
  have st := s₁.state l.names (show z' = replant solver w n x₁.cabinet m
    (tickets n m buf) (6*T) (shiftedTrials solver w n (6*T) x₁.trials) from rfl)
    (r.state u.first.typed u.first.state) iss hs ev
  obtain ⟨D₀,Y,v⟩ := r.resume_all u.first t r₁ st
  refine ⟨?_,?_⟩
  · intro i _ n₀
    rw [← root₀] at n₀ ⊢
    exact v.full.table.tolls.2 i n₀
  intro i x
  have s := v.restored.time i
  have a := u.first.flat i x
  have b : Repair.length (piles n z i) = 0 := by
    simp [Repair.length,a,(u.first.valid i).head.mpr a]
  rw [b] at s
  apply sub_eq_zero.mp
  exact abs_nonpos_iff.mp ((le_add_of_nonneg_right (Int.ofNat_nonneg _)).trans s)

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
