import FastLDMI.Audit.Closures.Expand
import FastLDMI.Blocking.Pipe.Tier.LiteSensor

/-!
# Passing a partially written color array to the next operation

The caller needs only equality on the page. In particular, a cached color
that is outside it can be used as an index into the separate stamp buffer;
it is never used to read the color array again.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open Finset LDMI Micro Arms.Dag Control FastLDMI.Steps
noncomputable section
variable {I A : Type} [LinearOrder I] {H U V : Finset I} {l : List I}
  {u v : I → Bool} {x y : Mask I} {a b : Tag I} {k : I}


variable [Fintype I] {p r : I → I}

def Local (H : Finset I) (r p : I → I) := ∀ i ∈ H, r i = p i

def copy (p old : I → I) (l : List I) :=
  sweep (fun i => ⟨p i,[.fetch]⟩) old l

theorem copy_ok (p old : I → I) (s : Supplied H l) :
    Local H (copy p old l).value (view H p) ∧
      (copy p old l).events.length ≤ 1+H.card*6 := by
  refine ⟨?_,?_⟩
  · intro i h
    simp only [copy,sweep_cell _ _ i ((s.1 i).mpr h),visible h]
  rw [← s.2]
  exact sweep_le _ _ (n:=1) (fun _ => le_rfl) _

variable {X : Type} [LinearOrder X] [Fintype X] {d : Order X} (q : Room d)

def launch (p old : I → I) (l : List I) (K : Type) : MM.Result (Sensor q I K) :=
  let u := Registry.create q id ∅
  let z := copy p old l
  let frame : List Event := [.load,.load,.load,.load,.allocate,.load,.store,.store,
    .jump,.literal,.store,.store,.store,.jump]
  ⟨⟨z.value,u.value,.idle⟩,callWith 3+u.cost+frame.length+z.events.length⟩

theorem launch_ok (p old : I → I) (s : Supplied H l) (K : Type) :
    let x := launch q p old l K
    let y := Sensor.start q H p K
    Local H x.value.color y.value.color ∧ x.value.gate = y.value.gate ∧
      x.value.task = y.value.task ∧ x.cost ≤ y.cost := by
  obtain ⟨v,b⟩ := copy_ok p old s
  refine ⟨v,rfl,rfl,?_⟩
  change 7+_+14+(copy p old l).events.length ≤ 7+_+16+H.card*7
  omega

omit [Fintype I] in
theorem Local.update_ok (h : Local H r p) (e : Supplied H l) (m : Matches H x a)
    (old : I → I) :
    let u := update r old x l
    let v := Tag.update H p a
    Local H u.value v.value ∧ u.events.length ≤ v.cost := by
  obtain ⟨j,_,t⟩ := Lanes.update_ok e m r old
  refine ⟨?_,t⟩
  intro i b
  exact (j i b).trans (by simp only [Tag.update,h i b])

omit [Fintype I] in
theorem Local.group_ok (h : Local H r p) (e : Supplied H l) (a : k ∈ H)
    (old : I → Bool) :
    let u := group r k old l
    let v := Tag.group H p k
    Matches H u.value v.value ∧ u.events.length ≤ v.cost := by
  obtain ⟨⟨j,b⟩,t⟩ := Lanes.group_ok e r k old
  refine ⟨⟨?_,b.trans (by simp only [Tag.group,h k a])⟩,t⟩
  intro i s
  exact (j i s).trans (by simp only [Tag.group,in_fiber,h i s,h k a])

variable {o : Order I}

theorem Local.expand (h : Local H r p) (o : Order I) (U : Finset I) :
    Tag.expand o H r U = Tag.expand o H p U := by
  have z : stamp r U (entries o H) = stamp p U (entries o H) := by
    have w : (H ∩ U).image r = (H ∩ U).image p :=
      image_congr fun i b => h i (mem_inter.mp b).1
    rw [stamp_eq,stamp_eq,entries_set,w]
  have y : H.filter (fun i => r i ∈ (stamp p U (entries o H)).1) =
      H.filter (fun i => p i ∈ (stamp p U (entries o H)).1) :=
    filter_congr fun i b => by rw [h i b]
  simp only [Tag.expand,z,y]

theorem Local.cover_ok (h : Local H r p) (e : l = entries o H) (m : Shows H u U)
    (old buf : I → Bool) (out : I → I) :
    let a := cover r old buf u l out
    let b := Tag.cover o H p U
    Local H a.value b.value ∧ a.events.length ≤ b.cost := by
  obtain ⟨j,_,t⟩ := Lanes.cover_ok r old buf e m out
  refine ⟨?_,t⟩
  intro i b
  exact (j i b).trans (by simp only [Tag.cover,Tag.update,h.expand o U,h i b])

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
