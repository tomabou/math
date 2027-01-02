import NR15.Tier.UfAscent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

variable {p₀' : Pencil F} {S₀ : Outline F n} {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {V : Grid F}

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Release.Menu n} {H₀ : Set (Fin n)} {φ ξ : Fin n → Fin n}

open Spin.Deferred
variable {γ₀ ζ : Upper (Fin n)} {τ₀ : Account n} {vs : Grid F} {cap : ℕ}

variable {k₀ : ℕ} {x₁ : Pencil F} {y₁ : Atlas F}

structure Beginning (m : Menu n) (τ : Account n) (φ : Fin n → Fin n)
    (X H₀ L : Set (Fin n)) (d T : ℕ) (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F) :
    Prop where
  task : Under m τ φ X H₀ (Branched.rowBits n d)
  width : (Repair.printed z).1 = (n,d)
  state : State n 0 z
  typed : Proper n z
  safe : SoundAt (fun _ => (0:Fin n)) (evalAt n z.1.1.1.2) (currentPin n z) K
  flat : ∀ i ∉ X, (piles n z i).2.1 = 0
  valid : ∀ i, TrueDepth (piles n z i)
  room : Clearance m L z T

structure Resumed (m : Menu n) (τ : Account n) (φ : Fin n → Fin n)
    (X H₀ L : Set (Fin n)) (d T : ℕ) (z z₁ z₂ : Cabinet F) (y : Atlas F)
    (K J D : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  restored : Restored (invoice z₁ τ L J) (currentPin n z) (evalAt n z.1.1.1.2)
    (piles n z) K D y
  through : Ascent n (6*T) z₂ y.1 (distance (piles n z) (piles n z₁))
  full : Revived m τ φ X H₀ d (2+6*T) y.1 y.2 (transport D K) J M

namespace Arrival
variable (dock₁ : Arrival z R (initial n z K) τ.root J x₁ V C M)
include dock₁

theorem dims (s : (Repair.printed z).1 = (n,d)) : (Repair.printed x₁.cabinet).1 = (n,d) :=
  dock₁.width.trans s

theorem color : shade n z = shade n x₁.cabinet := by
  unfold shade
  rw [show (Repair.printed x₁.cabinet).1 = (Repair.printed z).1 from dock₁.width]

set_option maxHeartbeats 1400000 in
theorem resume_all (e : Beginning m τ φ X H₀ L d R z K)
    (v : Restored (invoice x₁.cabinet τ L G) (currentPin n x₁.cabinet)
      (evalAt n x₁.price) (piles n x₁.cabinet) C D y₁)
    (r : Rows (Pencil.vectors n x₁) (6*R) D y₁.1)
    (t : State n 2 y₁.1) :
    ∃ D₀ Y₀, Resumed m τ φ X H₀ L d R z x₁.cabinet y₁.1 (retrace R x₁.saved (6*R) y₁)
      K G D₀ Y₀ := by
  obtain ⟨D₀,h,g⟩ := dock₁.via.advance _ dock₁.color _ y₁ v r
  obtain ⟨Y₀,s,o⟩ := h.connect e.safe
  have a : (Repair.printed (retrace R x₁.saved (6*R) y₁).1).1 = (n,d) :=
    h.width.trans (congrArg (fun t => (n,t)) (congrArg Prod.snd (dock₁.dims e.width)))
  have k := h.shifted dock₁.toDock s.tolls.2 e.task.serves e.room
  exact ⟨D₀,Y₀,h,g,e.task,a,g.state t,s,o,h.permit s k e.task.closed e.flat e.valid⟩

end Arrival
end NR53.Repair.Actual.Middle.Veil
