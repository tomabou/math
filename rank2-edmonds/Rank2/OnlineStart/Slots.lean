import Rank2.OnlineStart.Item

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

open UniformDense (fill fill_same)

abbrev Entries (Y : Memory m p) :=
  Marks.VectorAt (Reader.positions Y)
    (fun i => Admissible (p:=p) (Y.forest.set i)) none

noncomputable def values (u : Entries Y) : Y.Change :=
  fun i => unpack (u.atJob i)

theorem filed (u : Entries Y) : UniformForest.State.Changes Y (values u) u.data :=
  fun i => unpacked (u.atJob i)

abbrev Tasks (Y : Memory m p) (X : Pointers Y.forest.active p)
    (Z : Bank A (Line m) (Fin p)) (c b : ℕ) :=
  ∀ o : Queue.Ref Y, Marks (Y.resetAt Z X o.idx) unpack c b

variable [Field K] [DecidableEq K] (l : Layout Y) (s : Tasks Y X Z c b)
    (h : K → ℕ) (y : Storage A K)

@[macro_inline] def visit (j : Fin m) : Run (Option (UniformForest.Receipt m p)) :=
  if hv : l.occupied j then
    let t := (s (l.ofRoot j hv)).run h y
    ⟨t.val.val,t.work+512,t.peak⟩
  else .step none 48

theorem idle (j : Fin m) (hj : j ∉ Set.range (Reader.positions Y)) :
    visit l s h y j = .step none 48 := by
  rw [visit,dite_eq_right (mt (l.occupied_iff j).mp hj)]

theorem visit_same (g : K → ℕ) (j : Fin m) :
    Same (visit l s h y j) (visit l s g y j) := by
  unfold visit
  split
  · next hv =>
    have he := (s (l.ofRoot j hv)).same h g y
    exact ⟨congrArg Subtype.val he.1,congrArg (·+512) he.2⟩
  exact ⟨rfl,rfl⟩

theorem valid (i : Y.nodes) :
    Admissible (Y.forest.set i) (visit l s h y (atRoot Y i)).val := by
  have ht := ((s (l.ofRoot (atRoot Y i) (l.here i))).run h y).val.property
  rw [visit,dite_eq_left (l.here i)]
  exact Eq.mp (congrArg (fun k => Admissible (Y.forest.set k)
    ((s (l.ofRoot (atRoot Y i) (l.here i))).run h y).val.val) (l.taken i)) ht

@[macro_inline] def sweep : Run (Entries Y) :=
  let v := fill (visit l s h y)
  ⟨⟨v.val,by
    intro i
    rw [show v.val.get _ = _ from Measure.value _ _]
    exact valid l s h y i,
    by
      intro j hj
      dsimp only [v]
      rw [Measure.value,idle l s h y j hj];rfl⟩,
    v.work,v.peak⟩

theorem sweep_same (g : K → ℕ) : Same (sweep l s h y) (sweep l s g y) := by
  have hx := fill_same (f:=visit l s h y) (f':=visit l s g y)
    (fun j => ⟨(visit_same l s h y g j).1,(visit_same l s h y g j).2⟩)
  have ext : ∀ a b : Entries Y, a.data = b.data → a=b := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ e
    cases (show a=b from e);rfl
  exact ⟨ext _ _ hx.val,hx.work⟩

end Rank2.OnlineStart

