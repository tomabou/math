import FastLDMI.Gale.Reach

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


/-- On the ordinary part, the ambient pairing is exactly the given
star map, with neither missing nor additional vertices. -/
structure Mirror (h q : V → V) (s : Finset V) : Prop where
  pair : Binary q
  same : ∀ i ∈ s, h i = q i
  fiber : ∀ i ∈ s, ∀ j, h j = h i ↔ q j = q i

namespace Mirror
variable (m : Mirror h q s)
include m

omit [Fintype V] [DecidableEq V] in
theorem sub (n : t ⊆ s) : Mirror h q t :=
  ⟨m.pair,fun _ u => m.same _ (n u),fun _ u => m.fiber _ (n u)⟩

omit [Fintype V] [DecidableEq V] in
theorem whole : Whole h s ↔ Whole q s :=
  ⟨fun w i n j e => w _ n j ((m.fiber _ n j).mpr e),
   fun w i n j e => w _ n j ((m.fiber _ n j).mp e)⟩

theorem shape : Shape h s ↔ Whole q s := two_shapes m.pair m.same Subset.rfl

theorem clean (c : Calm h B s) : Clean q B s :=
  ⟨m.pair,c.alt,m.whole.mp c.whole,fun _ n y => c.none _ n ((m.sub n).shape.mpr y)⟩

theorem calm (v : ∀ i, h (h i) = h i) (c : Clean q B s) : Calm h B s :=
  ⟨v,c.alt,m.whole.mpr c.whole,fun _ n y => c.none _ n ((m.sub n).shape.mp y)⟩

theorem test : sees h B s f g ↔ Arms.hit q B s f g := by
  constructor <;> rintro ⟨t,u,v,z⟩
  · exact ⟨t,u,(m.sub u).shape.mp v,z⟩
  exact ⟨t,u,(m.sub u).shape.mpr v,z⟩

theorem bright (e : X.zone ⊆ s) : Bright h B X ↔ X.Active q B := by
  refine ⟨fun u => ⟨(m.sub e).whole.mp u.whole,u.mem,u.one,fun _ n =>
    (m.sub e).test.mp (u.power _ n)⟩,fun u => ⟨(m.sub e).whole.mpr u.whole,u.mem,u.one,
    fun _ n => (m.sub e).test.mpr (u.power _ n)⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem paired : Gale.Paired h s := by
  intro i n
  by_cases p : q i = i
  · obtain ⟨j,⟨e,b⟩,_⟩ := m.pair.other i
    exact ⟨j,(m.fiber _ n j).mpr e,fun z => b (by rw [e,p,z])⟩
  exact ⟨q i,(m.fiber _ n _).mpr (m.pair.fix i),p⟩

end Mirror


end
end FastLDMI.Coast
