import NR15.Split.Width

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}

local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "col" => Lens.tone (fo) n
local notation "hotTape" => Lens.activeTape (fo) (sc)
local notation "cs" => Lens.coldStart (fo) (sc) g.shape U
local notation "frozenTape" => Lens.coldTape (fo) (sc)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (Lens.dressAt (fo) (sc) g.z))) F
local notation "startFee" => (fun j : Fin n => Lens.assign (fo) (sc) g.z.fee j.val)

/-- A split, before running the two postorder passes. -/
structure Launch (h : Pitch) (i : ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (J : Selection p) (S : Selection r) (book : Binder F) (side : EntryData F)
    (j t : ℕ) (g : Part F n) (c : Upper (Fin n)) (U : Finset ℕ)
    (tickets : vertices U → Ticket F n) (ρ : Fin n → Fin n) : Prop where
  prior : BeforePush task A w L O D J S book side j h.rows h.N h.H h.a h.b (h.width (i+1)) t g
  plan : Chosen h i g c U
  kit : DataAt h i g c U
  data : Loaded h i g c U tickets
  split : Freeze (tree g.shape U) (wait g.shape U) tickets g.fees
    (fun j => (focus h i g.z).assign (scale h i) g.z.fee j.val) ρ

namespace Launch
variable (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)
include x

theorem color : (col) = g.bits := x.prior.ready.tray.tint

theorem previous :
    O.now g.shape g.owner g.fees (signs (col)) book j D := by
  rw [x.color]
  exact x.prior.config.stock

theorem shelf :
    Shelf.Ok g.z g.shape g.root g.owner g.fees g.endFee (col) g.offer g.op g.edge := by
  rw [x.color]
  exact x.prior.ready.ok

theorem scene :
    Scene A w L J ((Branched.layout task).restrict x.prior.config.legs.sub)
      g.shape g.owner g.fees g.endFee (signs (col)) g.offer g.op g.edge
        (O.op D) (O.charge g.shape g.fees) := by
  rw [x.color]
  exact x.prior.config.history

def parent : Parent F (vertices U) n (k+1) (mates (Branched.layout task)) :=
  Lens.layer (a:=(Branched.layout task).restrict x.prior.config.legs.sub) x.data (enumerated U) x.scene (O.historic x.previous)

theorem above : Above x.parent O D book j :=
  ⟨x.previous,rfl,rfl,rfl⟩

theorem external (s : S₀.Nonempty) : (g.shape.zoneᶜ).Nonempty := by
  obtain ⟨j,y⟩ := s
  exact ⟨_, x.prior.config.legs.left ⟨j,y⟩⟩

theorem seats : Seats task S c (col) := by
  have l := x.prior.config.legs
  rw [x.color]
  have eq : c.zone = g.shape.zone := congrArg Spin.Structure.zone x.plan.freeze.canonical.same
  exact ⟨l.sub,eq.trans l.cover,l.color,l.blank⟩

end Launch


end NR15.Stairs
