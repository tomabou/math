import NR15.Split.Ready
import NR15.Split.Masked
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

open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {deck : Deck F} {E clocks : Mem ℕ}
local notation "oldCell" => box f book (stub) (act) (Prod.fst (Prod.snd (Prod.snd side)))

variable {m₁ : Chart.Marks F}

theorem same_hidden (j : Fin n) : j ∈ f.shape.hidden ↔ j ∈ g.shape.hidden :=
  (s.covers.part j).trans (x.parent.cover.part j).symm

theorem tagged (y : x.Sun u) (v : Tag task A J S O D g m₁) :
    Tag task A J S x.parent x.writer u m₁ := by
  constructor
  · intro l a
    rw [y.bits,x.color]
    rw [y.shape,←s.space] at a
    exact v.face l fun q => a (f.shape.hidden_subset ((s.same_hidden _).mpr q))
  exact fun sub => (v.saved sub).same (fun z => DFunLike.congr_fun y.input.symm z)

theorem masked (y : x.Sun u) (hi : i ≤ h.d)
    (face : SeenAt task J g) (inner : Masked h (i+1) task J g deck) :
    Masked h i task J u (deposit i deck (Lift.same n) (oldCell)) := by
  intro l _
  let a := (Branched.layout task).leg (l,false)
  change moreBits _ _ _ a.val = true ↔ l ∈ J
  rw [show h.d+1-i = (h.d+1-(i+1))+1 by omega]
  simp only [moreBits,deposit,store_same,box,Lift.same,tab_in _ _ a.isLt,id_eq]
  change ((if f.z.cut a.val = true then moreBits _ _ _ a.val else f.lit a.val) = true ↔ l ∈ J)
  simp only [s.ready.ok.virtual]
  split
  · rename_i p
    rw [moreBits.eq (deck':=deck) (fun j w => store_other _ _ (by omega))]
    exact inner l ((s.same_hidden _).mp p)
  rename_i p
  rw [show f.lit a.val = g.bits a from congrFun
    ((s.ready.tray.tint.trans s.bits).trans x.color) a]
  exact face l (mt (s.same_hidden _).mpr p)

end Ice
end Launch


end NR15.Stairs
