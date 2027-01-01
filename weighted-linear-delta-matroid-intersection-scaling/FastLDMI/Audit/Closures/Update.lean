import FastLDMI.Audit.Closures.Sweep

/-! The page-local color update, the union of two masks, and preparation
of a single class all use point reads and one write per address. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open Finset LDMI Micro Arms.Dag Control FastLDMI.Steps
noncomputable section
variable {I A : Type} [LinearOrder I] {H U V : Finset I} {l : List I}
  {u v : I → Bool} {x y : Mask I} {a b : Tag I} {k : I}


def updateAt (p : I → I) (x : Mask I) (i : I) : Evaluation I :=
  if x.bits i then
    ⟨x.low.getD i,[.fetch,.branch,.load,.tag,.branch,.load]⟩
  else ⟨p i,[.fetch,.branch,.fetch]⟩

def update (p old : I → I) (x : Mask I) (l : List I) : Evaluation (I → I) :=
  let w := sweep (updateAt p x) old l
  ⟨w.value,[.load,.load,.load,.store,.store,.store,.jump,.allocate] ++
    w.events ++ [.load,.store,.jump]⟩

theorem update_ok (e : Supplied H l) (m : Matches H x a) (p old : I → I) :
    let u := update p old x l
    let v := Tag.update H p a
    (∀ i ∈ H, u.value i = v.value i) ∧ (∀ i ∉ H, u.value i = old i) ∧
      u.events.length ≤ v.cost := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    simp only [update,sweep_cell _ _ i ((e.1 i).mpr h),updateAt,Tag.update,m.1 i h,m.2]
    split <;> rfl
  · exact fun i h => sweep_off _ _ i (mt (e.1 i).mp h)
  have f (i : I) : (updateAt p x i).events.length ≤ 6 := by
    unfold updateAt
    split <;> simp
  have b := sweep_le _ old f l
  rw [e.2] at b
  simp only [update,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 2+7+3+H.card*11
  omega

def eitherAt (x y : Mask I) (i : I) : Evaluation Bool :=
  ⟨x.bits i || y.bits i,[.fetch,.fetch,.arithmetic]⟩

def join (old : I → Bool) (x y : Mask I) (l : List I) : Evaluation (Mask I) :=
  let r := sweep (eitherAt x y) old l
  let v := match x.low,y.low with
    | none,q => q
    | p,none => p
    | some i,some j => if i ≤ j then some i else some j
  ⟨⟨r.value,v⟩,[.load,.load,.load,.load,.tag,.branch,.tag,.branch,.compare,.load,
    .allocate,.load,.load,.jump] ++ r.events ++ [.store,.store,.jump]⟩

theorem join_ok (e : Supplied H l) (m : Matches H x a) (n : Matches H y b) (old : I → Bool) :
    let u := join old x y l
    let v := Tag.union H a b
    Matches H u.value v.value ∧ u.events.length ≤ v.cost := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i h
    simp only [join,sweep_cell _ _ i ((e.1 i).mpr h),eitherAt,Bool.or_eq_true,
      m.1 i h,n.1 i h,Tag.union,mem_union]
  · simp only [join,m.2,n.2,Tag.union]
    cases a.low <;> cases b.low <;> simp only [earlier,min_def]
    split <;> rfl
  have f (i : I) : (eitherAt x y i).events.length ≤ 3 := le_rfl
  have c := sweep_le _ old f l
  rw [e.2] at c
  simp only [join,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 4+2+1+5+5+5+H.card*8
  omega

def equalAt (p : I → I) (k : I) (i : I) : Evaluation Bool :=
  ⟨decide (p i = k),[.fetch,.compare]⟩

def group (p : I → I) (k : I) (old : I → Bool) (l : List I) : Evaluation (Mask I) :=
  let h := p k
  let t := sweep (equalAt p h) old l
  ⟨⟨t.value,some h⟩,[.fetch,.load,.load,.store,.store,.jump,.allocate] ++
    t.events ++ [.store,.store,.store,.jump]⟩

theorem group_ok (e : Supplied H l) (p : I → I) (k : I) (old : I → Bool) :
    let u := group p k old l
    let v := Tag.group H p k
    Matches H u.value v.value ∧ u.events.length ≤ v.cost := by
  refine ⟨⟨?_,rfl⟩,?_⟩
  · intro i h
    simp only [group,sweep_cell _ _ i ((e.1 i).mpr h),equalAt,decide_eq_true_eq,
      Tag.group,in_fiber,h,true_and]
  have f (i : I) : (equalAt p (p k) i).events.length ≤ 2 := le_rfl
  have c := sweep_le _ old f l
  rw [e.2] at c
  simp only [group,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 1+5+5+5+H.card*7
  omega

def pairAt (u v : I → Bool) (k : I) (i : I) : Evaluation Bool :=
  ⟨decide (i = k) || u i || v i,[.compare,.fetch,.arithmetic,.fetch,.arithmetic]⟩

def together (u v : I → Bool) (k : I) (old : I → Bool) (l : List I) : Evaluation (I → Bool) :=
  let t := sweep (pairAt u v k) old l
  ⟨t.value,[.load,.load,.load,.load,.store,.store,.store,.store,.jump,.allocate] ++
    t.events ++ [.store,.jump]⟩

theorem together_ok (e : Supplied H l) (m : Shows H u U) (n : Shows H v V)
    (k : I) (old : I → Bool) :
    let a := together u v k old l
    let b := Parcel.together H U V k
    Shows H a.value b.value ∧ a.events.length ≤ b.cost := by
  refine ⟨?_,?_⟩
  · intro i h
    simp only [together,sweep_cell _ _ i ((e.1 i).mpr h),pairAt,Bool.or_eq_true,
      decide_eq_true_eq,m i h,n i h,Parcel.together,mem_inter,h,true_and,
      mem_insert,mem_union,or_assoc]
  have f (i : I) : (pairAt u v k i).events.length ≤ 5 := le_rfl
  have c := sweep_le _ old f l
  rw [e.2] at c
  simp only [together,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 12+9+H.card*10
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
