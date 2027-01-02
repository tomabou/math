import NR15.Split.Reserve
import NR15.Split.Sun
import NR15.Flag.LookNarrow
import NR15.Flag.LookLarge
import NR15.Flag.ChimePush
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



open NR15.Root.Carve NR15.Root.Slice
local notation "act" => Lens.hiddenAt (fo) (Lens.cover (fo) (sc))
local notation "stub" => (Lens.cover (fo) (sc),g.chart)
local notation "led" => (Lens.dressAt (fo) (sc) g.z)

variable {x : Launch h i task A w L O D J S book side j t g c U tickets ρ}
namespace Ice
variable (s : x.Ice f)
include s

open NR15.Flag.Lobby
open NR53.Wedge.Spin.Deferred.Nested.Cut.Chime

theorem lit : f.lit = Lens.bits (fo) :=
  congrArg (fun t : Pivot.Scroller F => t.1.board.2.1) s.actual

theorem first : FirstOn f.bits Set.univ := by
  rw [s.bits,x.head]
  exact front _ _

theorem birth (y : x.Sun u)
    (l : LightOrder n f.chart f.lit h.N h.H h.a) (sz : h.rows ≤ n)
    (low : i < h.d → Low h.N h.H (h.far (i+1)+1) g.shape g.chart g.bits (h.depth (i+1)))
    (hi : i ≤ h.d) (lim : j ≤ h.H*h.H) :
    Birth h i O g D j book x.parent u f (cs) (stub) (act) side.2.2.1 := by
  have v := s.reserve l
  refine ⟨hi,s.first,?_,lim,x.above,v,?_,?_,?_,y.fresh hi,?_⟩
  · rw [s.bits,x.head,count_front sz]
  · exact fun j => (s.live j).trans (s.zone j)
  · exact large_of_choice (chosen_rule x.prior.ready x.plan) rfl rfl rfl (s.bits.trans x.color) v
  · exact Usable.narrow (hot:=u) low (by rw [y.shape];exact x.plan) s.chart rfl s.bits
      x.color.symm (Stowed.ready s.ready)
  have p := s.quiet
  rw [s.chart] at p
  have z : Lens.Ready (fo) (sc) u.shape g.shape U g.owner g.fees g.endFee g.offer g.op := by
    rw [y.shape];exact x.plan
  have u₀ : Lens.loaded (fo) (sc) u.shape g.shape U g.owner g.fees g.endFee g.offer g.op tickets := by
    rw [y.shape];exact x.data
  have e := y.shadow
  rw [y.bits] at e
  exact Chime.push z u₀ p rfl rfl rfl s.chart rfl y.bits s.bits x.color.symm y.actual e v
    y.config.stock y.ready.ok x.prior.ready.ok

end Ice
end Launch


end NR15.Stairs
