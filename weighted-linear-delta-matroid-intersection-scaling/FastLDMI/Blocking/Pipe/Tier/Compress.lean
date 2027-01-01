import FastLDMI.Blocking.Pipe.Tier.Replace

/-! The actual grouped computation meets the invariant without intermediate full pivots. -/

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
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable (initial : Sound α g δ p) (method : Method d x θ C π α.bound)
    (old : Present g B k p bal y c₀)
    (hist : Begin α g Q B y.terms (zones y.stack.path))
    (last : During α g δ bal B y Q e)
    (short : e.paid < π.limit)
include initial method old hist last short

omit old in
theorem room : (δ.trim e.mask).card ≤ 3*π.limit ∧ π.quarter ≤ d.localRank := by
  have q := last.width hist.block initial
  have := method.tier
  omega

theorem squeezed (d₀ : Scope s R y.terms S y.stack.path y.cursor (rewind e.load y.stack.table))
    (n : (δ.trim e.mask).Nonempty) :
    Replaced α g δ bal k p C y e B c₀ Q (squeeze δ θ π x bal s R S y e).value := by
  have b := (room initial method hist last short).1
  have v := method.room
  have u := bal.rank
  obtain ⟨Q₀,A,l,h,f,rfl,e₀⟩ := last.track
  have g₁ : Arrayed (rewind e.load y.stack.table) A p d.globalRank :=
    ⟨old.habitat.array.originals,e₀.space.trans (Nat.div_le_self _ _),e₀.origin⟩
  have t : Below p (δ.trim e.mask) := by
    obtain ⟨_,T,r,W,m,_,j⟩ := hist.block
    exact initial.below.mono ((δ.trim_sub.trans last.sub).trans (j.symm ▸ union_subset_union r m))
  have y₀ := initial.segmented.sound.available h
  have reg := (y₀.trim_ok f.before f.sub).mpr f.regular
  have a := Tall.flipped method.fast g₁ f.before n reg t (by have := e₀.space;omega)
  have x₀ := turn y₀ f.sub f.before a
  have m := replace_packet h l f e₀ hist old last.stamp d₀ x₀ (Tall.append ..)
    (by rw [x₀.size];omega) C
  have z := (Front.delivered method.budget.permit.positive (standard bal) y.diagonal.cache e.load
    e₀.now.last (old.resident.before.trans old.habitat.le) s R S
      (Tall.batch θ π.seed x.base π.quarter (rewind e.load y.stack.table) (δ.trim e.mask)).value.2).1
  simp only [squeeze,(peel_eq ..).1,δ.clip_value,z]
  exact m


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
