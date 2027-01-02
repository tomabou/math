import NR15.Split.Sun
import NR15.Flag.PushMatch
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

namespace Launch
variable (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)


open NR15.Root.Carve NR15.Root.Slice
local notation "act" => Lens.hiddenAt (fo) (Lens.cover (fo) (sc))
local notation "stub" => (Lens.cover (fo) (sc),g.chart)
local notation "led" => (Lens.dressAt (fo) (sc) g.z)

open NR53.Repair.Actual.Middle.Veil.Release
local notation "cl₀" => Lens.coldJob n (fo) (sc) g.z g.cuts g.index
local notation "ch₀" => Lens.hotJob n (fo) (sc) g.z g.cuts g.index
local notation "ν₀" => Lens.strips n (Lens.depth (fo)) (Lens.bits (fo)) (Lens.cover (fo) (sc)) g.grid
local notation "ν₁" => Lens.exposure n h.N h.H h.a h.b (h.width (i+1)) (fo) (sc) g.z g.cuts g.index g.grid


include x

set_option maxHeartbeats 3600000 in
theorem materialize
    (hi : i ≤ h.d) (ht : h.height i ≤ h.width i * h.width i)
    (limit : Tilt.Limit n h.N h.H h.a h.b (h.width i)) (ex : S₀.Nonempty) :
    Lens.Request.Open (Lift.packet h i g) ∧ ∃ f u, x.Ice f ∧ x.Sun u := by
  obtain ⟨_,_,now,cl,ch,_,c₁,P₁,E₁,s,ar,ck,fr,z₁,z₂,b₁,b₂,e₁,_,cold,a₁,a₂,
    shadow,τ',Q₂,G,C,hot,scene,reads⟩ :=
    x.plan.split_store_both x.data x.kit (enumerated U) x.scene (O.historic x.previous)
      x.split x.shelf x.upper_count (x.external ex) (fun _ => rfl)
        x.lined (Chosen.anchored x.plan x.prior.ready ρ) limit (x.depth hi ht)
  let f : Part F n := ⟨z₁,ν₀,(report (cl₀)).2.1,(report (cl₀)).2.2,c₁,
    locked c.hidden g.root,g.owner,g.fees,startFee,col,P₁,E₁,nilForm F n⟩
  let u : Part F n := ⟨z₂,ν₁,(report (ch₀)).2.1,(report (ch₀)).2.2,c,
    newName c g.root ρ,ρ,startFee,τ',col,Q₂,G,C⟩
  have a : Part.Ready f h.N h.H h.a h.b (h.width (i+1)) := cold
  have b : Part.Ready u h.N h.H h.a h.b (h.width i) := hot
  refine ⟨Lift.available x.prior.ready cl ch ?_,f,u,
    ⟨a,e₁,rfl,rfl,rfl,rfl,rfl,ck,?_,ar,fr,rfl,a₁⟩,
    ⟨b,rfl,rfl,rfl,⟨x.seats,now,scene⟩,reads,shadow,a₂⟩⟩
  · have p := a.tray.permit
    change Shell.Permit n h.N h.H h.a (h.b+1) (h.width (i+1)) z₁.old
      (report (cl₀)).2.1 (report (cl₀)).2.2 z₁.board.2.1 at p
    rw [e₁,b₁] at p
    exact p
  · rw [show f.chart = (frozenTape) from e₁]
    exact s

end Launch


end NR15.Stairs
