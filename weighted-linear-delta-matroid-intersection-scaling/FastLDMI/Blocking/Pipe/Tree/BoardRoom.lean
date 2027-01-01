import FastLDMI.Blocking.Pipe.Tree.Transport

/-! Conditions on the size profile used to instantiate the padded solver. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

open Board

structure Room (d : Curve.Sizes) (p k G : ℕ) : Prop where
  even : d.capacity%2=0
  height : d.capacity ≤ 2^k
  rank : d.globalRank ≤ d.capacity
  spare : 2*p + stake p + 2*d.trail*min G (p+1) ≤ d.capacity
  bound : min G (p+1) ≤ d.successes

theorem Room.limit (a : Room d p k G) : p ≤ d.capacity := by
  have t := a.spare;omega

theorem Room.valid {o : Board T I d.capacity} (a : Room d o.num k G) (live : Finset T)
    (h : Alt A) (w : ∀ U, Reg A (axes ∅ U) → U = ∅) :
    ValidStart anchor (o.pad A) k o.num (o.terms live) (o.pairs univ) (min G (o.num+1)) := by
  have b := o.inside live univ
  refine ⟨o.clean a.even h w,o.separate ..,b.mono subset_union_left,b.mono subset_union_right,
    a.height,a.rank,?_,a.bound⟩
  have t : (o.pairs univ).card ≤ o.num := by rw [o.all_size,num];omega
  have v : stake (o.pairs univ).card ≤ stake o.num :=
    Nat.mul_le_mul t (Nat.add_le_add_right (Nat.log_mono_right t) _)
  have r := a.spare
  omega

theorem transport_price (h : 2*ll.len+tt.len ≤ d.capacity) (o : Board T I d.capacity)
    (A : Mat (Axes T I) K) (live : Finset T) (F : SetOf d) :
    transportTime tt ll h o A live F t ≤ 1000*(d.capacity+1)^2 + t := by
  have a := make_time tt ll h
  have b := (o.load_spec A live).2
  have r := (o.unload_spec tt ll F).2
  simp only [transportTime,Activation.lane_time,callWith,fields,fetch1,store1,sendArgs,
    produce,returnArgs,pass1,arith1,test1]
  ring_nf at a b r ⊢
  omega

end Boarding

end
end FastLDMI.Blocking.Tree
