import FastLDMI.Blocking.Pipe.Tier.WideRestore

/-! A fresh direct factorization after an epoch preserves the active residual and installs exactly the clipped width. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
open Epoch
namespace Wide
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {δ₀ : Latch (Index d)}

variable {edge : Slots} {w : ℕ}

theorem recover (s : Epoch.Sound α g δ p)
    (r : Present g A k p bal y c₀) (u : Epoch.Begin α g Q A y.terms (zones y.stack.path))
    (o : (underlying y.stack.table).Represents α.matrix)
    (h : Wall.height y.diagonal.cache 0) (n : (δ.trim Q).Nonempty)
    (w : d.globalRank = d.capacity) (v : MM.Schur.Good θ.wide) :
    Recovered α δ g k p bal Q A y c₀ (remake δ θ Q y).value := by
  have g₀ : Arrayed (underlying y.stack.table) α.matrix p d.globalRank :=
    ⟨r.habitat.array.originals,Nat.zero_le _,o⟩
  have b : Below p (δ.trim Q) := by
    obtain ⟨_,F,t,I,m,_,j⟩ := u.block
    exact s.below.mono (δ.trim_sub.trans (j.symm ▸ union_subset_union t m))
  have m := s.segmented.sound
  have e := (m.trim_ok u.step.before u.step.sub).mpr u.step.regular
  have j : (underlying y.stack.table).table.pending.length+(δ.trim Q).card ≤ d.globalRank := by
    rw [w]
    simpa [underlying] using card_le_univ (δ.trim Q)
  have a := Shuttle.flipped (θ:=θ) v g₀ u.step.before n e b j
  have t := turn m u.step.sub u.step.before a
  have f := substitute r u t
  simp only [remake,δ.clip_value]
  refine ⟨⟨_,rfl⟩,⟨?_,?_,h⟩,_,f⟩
  · simp only [Ledger.restore,Shuttle.append]
    exact o
  simp only [Ledger.restore,Shuttle.append,Physical.extend,Buffer.add,List.length_append,
    underlying,List.length_nil,Nat.add_zero]
  exact t.valid.count.trans t.size

end Wide

end
end FastLDMI.Blocking.Tree.Tier
