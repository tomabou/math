import NR15.Flag.MZBack
import NR15.Flag.MZArrival
import NR15.Flag.MZLimit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

abbrev Output (F : Type) := Pivot.Scroller F × Grid F × Grid F
abbrev EntryData (F : Type) := Addr × Mem F × Mem ℕ × Mem Bool
abbrev Rig (F : Type) := ((ℕ × ℕ) × Mem ℕ × Mem ℕ) × Output F
abbrev Side (F : Type) := ℕ × EntryData F

def rig (n d : ℕ) (l w : Mem ℕ) (z : Shelf F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (V U : Grid F) : Rig F :=
  (((n,d),l,w),(z,D,p₀),V,U)
def side (r : ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) (marks : Mem Bool) : Side F :=
  (r,u,h,a,marks)

namespace Rig
variable (x : Rig F)
abbrev width := x.1.1.1
abbrev rows := x.1.1.2
abbrev direct := x.1.2.1
abbrev back := x.1.2.2
abbrev tray := x.2.1.1
abbrev cuts := x.2.1.2.1
abbrev addr := x.2.1.2.2
abbrev read := x.2.2.1
abbrev low := x.2.2.2
def start := seed x.width x.direct x.back x.tray.old x.cuts x.addr

def reindex (left : Bool) (V : Grid F) :=
  if left then Migrate.grid x.width x.rows x.direct V else ungrid x.width x.rows x.direct V

def moved (left : Bool) : Shelf F :=
  if left then shelf x.width x.rows x.direct x.back x.tray x.start.transform
  else rear x.width x.rows x.direct x.back x.tray x.start.transform

def physical (left : Bool) : Output F :=
  ((x.moved left,x.cuts,x.start.rewrite),x.reindex left x.read,x.reindex left x.low)
def carry (s : Side F) : EntryData F :=
  (address x.width s.1 x.direct x.back s.2.1,sign x.width x.direct s.2.2.1,
   labels x.width x.direct x.back s.2.2.2.1,badge x.width x.direct s.2.2.2.2)

end Rig

def backward (x : Rig F) := x.physical false
def forward (x : Rig F × Side F) := (x.1.physical true,x.1.carry x.2)

def Fits (x : Rig F) (N H : ℕ) := Limit x.start x.rows N H
variable {l₁ w : Mem ℕ}

theorem Pass.fits (v : Pass n d lo N H z V U D p₀ c f ρ π τ Q A₀ A e l₁ w) :
    Fits (rig n d l₁ w z D p₀ V U) N H :=
  ⟨v.count,v.room,v.runs,v.cap,v.rows⟩

open Wedge.Spin.Crop
variable {b₀ M₀ : ℕ}

namespace Entry
variable (v : Entry task d N H M lo b t L C b₀ M₀ ν marks z V U D p₀ u h a
    c f ρ π τ χ Q A₀ A e l₁ w)
include v

theorem fits : Fits (rig n d l₁ w z D p₀ V U) N H := by
  have y := v.cuts
  have r := v.scale.rank
  exact ⟨v.count,v.scale.room,by change D.1+1 ≤ H*H;omega,v.scale.cap,
    show d ≤ H*H by omega⟩

theorem front (s : S ⊆ S₀) :
    let y := seed n l₁ w z.old D p₀
    ∃ ξ P E, UpperFrame e.toEmbedding c ξ ∧ Tracks e.toEmbedding A₀ E ∧
      Projects e.toEmbedding Q P ∧
      Grant (shift e task) s d N H M lo b t L C (ν ∘ e) (badge n l₁ marks)
        (shelf n d l₁ w z y.transform) (Migrate.grid n d l₁ V) (Migrate.grid n d l₁ U)
        D y.rewrite (address n r l₁ w u) (sign n l₁ h) (labels n l₁ w a)
        ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) P E (A.pull (incl F e.toEmbedding)) :=
  v.arrival s (seed_trace v.code v.travel.bound)

end Entry
end NR15.Flag.Macro.Migrate
