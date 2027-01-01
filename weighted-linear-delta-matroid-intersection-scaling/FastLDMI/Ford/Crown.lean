import FastLDMI.Ford.Join

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ford
open Arms Polar Gale Coast Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H u v a b w δ : Finset V}
    {f g x y : V → K} {A X Y : Site V K} {p i j : V} {l : List V}
    {L P R : List (Site V K)}

variable {r : Step h B s f A t}


/-- Ordinary sites have the empty list and empty star when a distinguished
star is not used. A nonempty comparison list consists of a single fiber's
noncentral elements. -/
structure Crown (h : V → V) (H : Finset V) (l : List V) : Prop where
  arms : ∀ i ∈ H, ∀ j, h j = h i → h j ≠ j → j ∈ l
  common : ∀ i ∈ l, ∀ j ∈ l, h j = h i

variable {m₀ : Crown h H l}

namespace Crown
include m₀

theorem trim (n : Whole h s) (x : More H l a b) :
    More H l (a ∩ s) (b ∩ s) := by
  constructor
  · intro i j d
    obtain ⟨k,e⟩ := mem_inter.mp j
    exact mem_inter.mpr ⟨x.out _ k d,e⟩
  intro i j d
  obtain ⟨k,e⟩ := mem_inter.mp j
  obtain ⟨v,g,h,y⟩ := x.arm _ k d
  exact ⟨v,mem_inter.mpr ⟨g,n i e v (m₀.common _ d _ h)⟩,h,y⟩

theorem present (x : Coast.Real h s a) (n : Whole h s) (y : More H l a b) :
    (b ∩ s).Nonempty := by
  obtain ⟨i,v⟩ := x.nonempty
  by_cases z : i ∈ H
  · obtain ⟨_,j,⟨w,g,t⟩,_⟩ := x.legal _ v
    have d := m₀.arms i z j g t
    obtain ⟨u,k,r,_⟩ := y.arm j w d
    exact ⟨u,mem_inter.mpr ⟨k,n _ (x.sub w) u (m₀.common _ d _ r)⟩⟩
  exact ⟨i,mem_inter.mpr ⟨y.out _ v z,x.sub v⟩⟩

theorem part (n : Whole h s) (x : More H l a b) (e : t ⊆ a) (u : t ⊆ s) :
    More H l t (b ∩ s) := by
  have w := m₀.trim n x
  exact ⟨fun _ k => w.out _ (mem_inter.mpr ⟨e k,u k⟩),
    fun _ k => w.arm _ (mem_inter.mpr ⟨e k,u k⟩)⟩

end Crown

theorem End.maximal (m₀ : Crown h H l) (n : Whole h t)
    (y : End H l h B t f (B A.pivot) a)
    (x : Finish h B t f A b) (z : More H l a b) : a = b := by
  rcases y with ⟨rfl,e⟩|⟨v,y⟩ <;> rcases x with ⟨rfl,k⟩|x
  · rfl
  · exact (e x.seen).elim
  · simpa using m₀.present v.1 n z
  exact y _ z x


end
end FastLDMI.Ford
