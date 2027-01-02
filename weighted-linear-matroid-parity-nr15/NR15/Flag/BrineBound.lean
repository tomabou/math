import NR15.Flag.BrineActive
import NR15.Flag.PaleSlipFinal
/-! Only genuinely black arms contribute to the contact rectangle.
This avoids charging a full-width scan per entering pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave Torch

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Root
variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} {A : Matrix (Fin N) (Fin N) F}
    {pay : Fin m → ℤ} {Y : Publication F N (Fin m)}
    {M : Fold.Panel F} {a : Fold.Slot x} {I : Ids}
    (R : Profile M x τ f)

variable {B : Wedge.Form F (Fin N → F)} (pass : Pale.Walk x A τ f pay s Y B E)
    {W : Fin N → Fin N → F} (ws : Physical x s (Fold.bot a) (Fold.hub R.sound a) W)
    (keys : Function.Injective (fun i : Fin N => ξ i.val))

local notation "hub₀" => (Fold.hub (Profile.sound R) a)
local notation "bot₀" => (Fold.bot a)
local notation "top₀" => (Fold.top a)
local notation "p₀" => (paper M a I false)
local notation "p₁" => (paper M a I true)


variable {w : Request F} (ticket : w.1.1 = (Slip.clear M,a.val,I))
    {shift : ℤ}
local notation "measure₀" => (wageOn N x bot₀ hub₀)
local notation "cap₀" => (Pale.cap x top₀ bot₀ hub₀)
local notation "order₀" => ((w,p₁,shift) : Order F)


theorem marked_le (x : Counter.Handle) :
    (selected x.1).1 ≤ (Counter.active x).1 := by
  change (positions x.1).1 ≤ _
  rw [positions_size,(Counter.names x).2]
  apply card_le_card_of_injOn (fun i => Bundle.count x.1 - i)
  · intro j t
    obtain ⟨h,q⟩ := mem_filter.mp t
    have l := mem_range.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),?_⟩
    rw [Counter.marked,Nat.sub_sub_self l.le,q,Bool.or_true]
  intro i h j k e
  have i₀ := mem_range.mp (mem_filter.mp h).1
  have j₀ := mem_range.mp (mem_filter.mp k).1
  change Bundle.count x.1-i = Bundle.count x.1-j at e
  omega

variable {d₀ : Ordered.Ledger F N (Fin m)}
    (st : Bundle.Stores d₀ w.1.2.1.1)
    (cell : AtCell x Y s (Fold.bot a) (Fold.hub R.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)

local notation "plan₀" => (Slip.draft (job w))
local notation "core₀" => (Fold.Core (Profile.sound R) a)
local notation "body₀" => (Fold.Body (Profile.sound R) a)
local notation "black₀" => (Fold.black x core₀)
include R ticket st cell white

theorem black_bound :
    Batch.widthOf plan₀ ≤ #black₀+1 :=
  cell.marked white (fun _ h => Fold.in_core.mpr h) st

theorem linear :
    cost order₀ ≤ 1 + #core₀ + #(body₀ \ core₀)*(#black₀+1) +
      (#core₀+2*I.1+I.1*(#black₀+1)) + #body₀ := by
  have c : d₀.n + 1 ≤ #core₀ := cell.width (fun _ h => Fold.in_core.mpr h)
  have s₀ : Batch.pairs plan₀ = I.1 := congrArg (fun y => y.2.2.1) ticket
  have t : Counter.width (Batch.handle plan₀) = d₀.n + 1 := congrArg (·+1) st.len
  have v : (Fold.fringe (Slip.shelf w.1.1)).1 = #(body₀ \ core₀) := by
    rw [ticket]
    exact (R.more a).fringe.card
  have d : (Torch.seats p₁).1 = #body₀ := (R.more a).body.card
  have m := black_bound R ticket st cell white
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) d.le
  · exact Nat.add_le_add_left (st.len.trans_le ((Nat.le_succ _).trans c)) _
  · exact Nat.mul_le_mul v.le ((marked_le w.1.2.1).trans m)
  change Batch.tally plan₀ ≤ _
  rw [Batch.tally,t,Batch.width,s₀]
  exact Nat.add_le_add (Nat.add_le_add_right c _) (Nat.mul_le_mul_left _ m)

end NR15.Flag.Aux.Brine

