import Rank2.UniformForest.InteriorAnswer
import Rank2.UniformForest.Catalog
import Rank2.Forest.Demand

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical
variable {U : Finset Y.nodes} {v : Vote m p}

abbrev Marked (U : Finset Y.nodes) := {o : Ref Y // o.idx ∈ U}

noncomputable def which (u : Marked U) : U :=
  ⟨u.val.idx,u.property⟩

noncomputable def position (Y : Memory m p) (U : Finset Y.nodes) : U ↪ Fin m :=
  ⟨fun i => atRoot Y i.val, fun _ _ h => Subtype.ext (distinct_roots Y h)⟩

@[noinline] def both (x y : Bool) := x && y

@[macro_inline] def tagged (l : Layout Y)
    (flag : Fin m → Bool)
    (ok : ∀ j, flag (atRoot Y j) = true ↔ j ∈ U) :
    Catalog (which (U:=U)) (position Y U) where
  flag i := both (l.occupied i) (flag i)
  valid i := by
    change both (l.occupied i) (flag i) = true ↔ _
    rw [both,Bool.and_eq_true]
    constructor
    · rintro ⟨h,hf⟩
      let o := l.ofRoot i h
      have hh : i = atRoot Y o.idx := o.ok
      exact ⟨⟨o.idx,(ok _).mp (hh ▸ hf)⟩,hh.symm⟩
    rintro ⟨j,rfl⟩
    exact ⟨l.here _,(ok _).mpr j.property⟩
  name i := i.val.root
  code i := i.val.ok
  atKey i hi := by
    have ho := (Bool.and_eq_true _ _).mp hi
    let o := l.ofRoot i ho.1
    have hh : i = atRoot Y o.idx := o.ok
    exact ⟨o,(ok _).mp (hh ▸ ho.2)⟩
  lift _ _ := rfl

@[macro_inline] def outside (l : Layout Y) (v : Vote m p) :
    Catalog (which (U:=(v.view Y).outside)) (position Y _) :=
  tagged l (fun i => (v.outside.get i).isSome)
    (fun i => by simp [Reserve.vote,Vote.view,Reserve.positive])

@[macro_inline] def selected (l : Layout Y) (u : Answer Y) :
    Catalog (which (U:=u.view.chosen)) (position Y _) :=
  tagged l u.chosen.get u.listed

def focal (U : Finset (Fin m)) : U ↪ Fin m :=
  ⟨Subtype.val,Subtype.val_injective⟩

@[macro_inline] def starts (Y : Memory m p) (v : Vote m p) :
    Catalog id (focal (v.view Y).starts) where
  flag i := (v.starts.get i).isSome
  valid i := by
    constructor
    · exact fun h => ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact (Finset.mem_filter.mp j.property).2
  name := Subtype.val
  code _ := rfl
  atKey i hi := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  lift _ _ := rfl

@[macro_inline] def entry (v : Vote m p) (j : (v.view Y).starts) : Entrance m p :=
  (v.starts.get j.val).get (Finset.mem_filter.mp j.property).2

@[macro_inline] def ray (v : Vote m p) (j : Marked (v.view Y).outside) : Ray m p :=
  (v.outside.get j.val.root).get (by rw [j.val.ok]; exact (Finset.mem_filter.mp j.property).2)

theorem ray_ok (v : Vote m p) (j : Marked (v.view Y).outside) :
    ray v j = (v.view Y).third (which j) := by
  unfold ray
  simp only [j.val.ok]
  rfl

end Rank2.UniformForest.Interior
