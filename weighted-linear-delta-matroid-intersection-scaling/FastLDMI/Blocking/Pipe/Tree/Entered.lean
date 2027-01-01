import FastLDMI.Blocking.Pipe.Tree.Execute

/-! Starting a campaign from a fresh physical table and a clean paired set. -/

namespace FastLDMI.Blocking.Tree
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
variable {goal gain count calls time check work vol : ℕ} {c₁ : Archive.Context d K}

structure ValidStart (g : Index d → Index d) (A : Sq K d.capacity)
    (k p : ℕ) (S R : SetOf d) (goal : ℕ) : Prop where
  clean : Arms.Clean g A R
  separate : Disjoint S R
  physical : Below p S
  inside : Below p R
  height : d.capacity ≤ 2^k
  rank : d.globalRank ≤ d.capacity
  room : p + R.card + stake R.card + 2*d.trail*goal ≤ d.capacity
  bound : goal ≤ d.successes

theorem ValidStart.initialize (w : ValidStart g A k p S R G) (axis : Axis (Index d)) :
    ∃ ll z t, Expanded axis g A A k p d.globalRank p R (Physical.beginTable A).value ll z t := by
  obtain ⟨u,v,f⟩ := Physical.beginTable_valid A
  have a : Arrayed (Physical.beginTable A).value A p d.globalRank :=
    ⟨fun i _ => v i,by rw [f];omega,u⟩
  have c := w.room
  exact expand axis w.height w.clean.alt a le_rfl w.rank w.inside (by omega)
    w.clean (fun _ _ _ _ => rfl)

theorem ValidStart.ready (w : ValidStart g A k p S R G) (a : Curve.Balanced d)
    (e : Expanded axis g A A k p d.globalRank p R (Physical.beginTable A).value ll z₀ t) :
    let y := entered d A S ll z₀ p (p+R.card)
    Present g A k p a y (initialContext S K p) ∧
    space y + 2*d.trail*G ≤ d.capacity := by
  have x := at_end e.march
  have r := w.room
  have v := reserve_of e.total.le
  refine ⟨⟨?_,?_,clear_ready a,rfl,rfl⟩,?_⟩
  · exact ⟨x ▸ w.clean,x ▸ e.march,w.clean.alt,w.physical,x ▸ w.separate,e.array,e.stock,
      e.slots,by simp only [entered];omega,w.height,w.rank⟩
  · refine ⟨⟨[],ll,rfl,.nil le_rfl,e.slots,?_,?_⟩⟩
    · simp [domain,labelsOf,initialContext,entered]
    exact ⟨by simp,by simp⟩
  · simp only [space,entered]
    omega

end
end FastLDMI.Blocking.Tree
