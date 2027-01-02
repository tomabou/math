import NR15.Split.Birth
import NR15.Split.Write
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

set_option maxHeartbeats 950000 in
theorem working (y : x.Sun u)
    (l : LightOrder n f.chart f.lit h.N h.H h.a) (sort : NR15.Canopy.Sorted n u.chart)
    (sz : h.rows ≤ n)
    (low : i < h.d → Low h.N h.H (h.far (i+1)+1) g.shape g.chart g.bits (h.depth (i+1)))
    (hi : i ≤ h.d) (lim : j ≤ h.H*h.H)
    (tower : Tower h deck clocks E (i+1) 0 O g) (safe : LogSafe h (E (i+1)) D j) :
    Working h i clocks task A w L x.parent x.writer J S (initial) side
      (h.rows+Fintype.card (vertices U)) u
        (deposit i deck (Lift.same n) (oldCell)) (Stack.push E i) := by
  have b := s.birth y l sz low hi lim
  refine ⟨⟨y.config,y.ready,y.given,y.check,sort,signal_margin y.ready.ok.tape.clean.build⟩,?_,?_⟩
  · refine tower.push b ?_ (Lift.mapped_same n) Move.idle (Nat.zero_le _) (Nat.zero_le _)
      (by exact Pitch.Enough.refl) ?_
    · rw [Stack.push_else _ (by omega : i+1 ≠ i)]
      exact safe
    intro k l _
    rw [Stack.push_else _ (by omega : k ≠ i)]
  rw [Stack.push_here]
  exact y.safe sz

set_option maxHeartbeats 850000 in
theorem packed (y : x.Sun u)
    (a : Lift.Job F)
    (hi : a.1 = i) (hd : a.2.1 = deck) (he : a.2.2.1 = E)
    (hn : a.2.2.2.1.1 = n)
    (h₁ : (Lift.live a.2.2.2).2 = (book,side))
    (h₂ : Lift.request a.2.2.2 = Lift.packet h i g) :
    Lift.run a = bunch u (initial) side
        (deposit i deck (Lift.same n) (oldCell)) (Stack.push E i) := by
  unfold Lift.run Lift.data
  rw [h₂,Lift.exposed x.prior.ready,hn]
  unfold Lift.write bunch liveAt box
  dsimp only
  rw [hi,hd,he,h₁,s.actual,y.actual]
  rfl

end Ice
end Launch


end NR15.Stairs
