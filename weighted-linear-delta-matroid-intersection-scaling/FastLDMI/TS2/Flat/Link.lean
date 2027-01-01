import FastLDMI.TS2.Flat.View

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

structure Link (h : V → V) (B : Matrix V V K) (f : V → K)
    (X : Site V K) (t : Finset V) : Prop where
  active : X.Active h B
  off : X.off f
  clean : Clean h B X.zone
  cross : Cross B X.zone t X.normal (B X.pivot)
  tail : Clean h B t
  viable : Route.Viable h B f X t

theorem View.step (v : View h B s f (X :: P) u) :
    ∃ t, s = X.zone ∪ t ∧ Link h B f X t ∧ View h B t f P u := by
  obtain ⟨t,x,rfl,c,m⟩ := v.march.step
  have l := v.clean.restrict subset_union_left x.whole
  have p := c.clean x v.clean
  have b := v.source X (.head _)
  refine ⟨t,rfl,⟨x,b,l,c,p,?_⟩,p,m,fun _ n => v.source _ (.tail _ n),v.blank,?_⟩
  · obtain ⟨r,h,g⟩ := v.reach X (.head _)
    rcases (Route.reachable x b l c p).mp g with a|a
    · exact a.1
    exact (a.flip.nonzero (fun i n => h i (disjoint_left.mp c.disjoint.symm n))).elim
  intro Y e
  obtain ⟨r,w,g⟩ := v.reach Y (.tail _ e)
  refine ⟨r,w,drop v.clean x c b ?_ g⟩
  have z := c.disjoint.mono_right (m.member e).2.1
  intro i n
  rw [w _ (disjoint_left.mp z n),w _ (disjoint_left.mp z x.mem),zero_mul]

theorem View.last (v : View h B s f [] u) (r : V → K) : ¬hit h B s f r := by
  rw [v.march.last]
  exact fun p => p.nonzero v.blank

theorem Link.skip (v : Link h B f X t) (z : X.off r) (q : Route.Answer h B t f r s) :
    Route.Answer h B (X.zone ∪ t) f r s :=
  Route.Answer.skip v.active v.off v.clean v.cross v.tail (fun b => b.2 z) q

theorem Link.take (v : Link h B f X t) (z : F.Rule h B X)
    (q : Route.Answer h B t f (B X.pivot) s)
    (i : Fin n) (b : F.starts r i) :
    Route.Answer h B (X.zone ∪ t) f r (F.pick i ∪ s) :=
  Route.Answer.take v.off v.clean v.cross v.tail v.viable (z.first _ _ b) q

end Flat

end
end FastLDMI.TS2
