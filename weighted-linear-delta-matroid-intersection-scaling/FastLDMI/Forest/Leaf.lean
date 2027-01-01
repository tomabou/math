import FastLDMI.Forest.Formation

/-!
# Initial ordinary pairs

At a leaf the two coordinates can have arbitrary integer prices.
An internal contact is allowed, including a nonzero tight contact.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {B : Matrix V V K} {h i : V} {q : V → ℤ}

theorem graph_horizontal (B : Matrix V V K) (x : H V → K) :
    On (graph univ B) x ↔ mom x = B *ᵥ pos x := by
  have a : top univ x = pos x := by ext; simp [top,spot,pos]
  have b : bot univ x = mom x := by ext; simp [bot,other,spot,mom]
  rw [graph_on,a,b]

theorem slide_empty (a : Alt B) : Same (graph ∅ 0) (slide B * graph ∅ 0) := by
  apply Same.eq_of_on ((slide_iso a).map (coord_plane _)) (coord_plane _)
  intro x e; rw [coord_on]; exact ⟨(slide_on.mp e).1,by simp⟩

theorem slide_all (a : Alt B) : Same (graph univ B) (slide B * graph univ 0) := by
  apply Same.eq_of_on ((slide_iso a).map (coord_plane _)) ((graph_plane ..).mpr a)
  intro x e
  exact (graph_horizontal ..).mpr (funext fun i => ((slide_on.mp e).2 _ (mem_univ _)).symm)

theorem vertical_ray (K : Type) [Field K] (h : V) :
    Ray h (Star.unitVec K h) (graph ∅ 0) := by
  simpa [pattern] using Ray.unit (K := K) h h

theorem horizontal_ray (a : Alt B) (p : Fintype.card V = 2) (d : i ≠ h) :
    Ray h (stem i B) (graph univ B) := by
  have e : ({i,h} : Finset V) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simp [d,p])
  have w (j : V) : j = i ∨ j = h := by
    have t : j ∈ ({i,h} : Finset V) := by rw [e]; simp
    simpa using t
  have k : Centered i B := by
    intro j u k v
    rw [(w j).resolve_left u,(w k).resolve_left v,a.diag]
  apply k.ray a
  rw [← e]
  unfold Single
  ext; simp only [mem_symmDiff,mem_insert,mem_singleton]; grind

namespace Table

def leaf (q : V → ℤ) (B : Matrix V V K) : Table V K where
  legal J := J = ∅ ∨ J = univ
  fee := cost q
  q := q
  map := slide B

theorem leaf_exact (a : Alt B) (w : Respects (-q) q B) (J : Finset V) :
    (leaf q B).Exact J (slide (tight q B) * graph J 0) := by
  have h := (coord_layer J q).map (slide_preserves a w)
  rw [score_eq,lead_slide] at h
  exact h

theorem leaf_good (a : Alt B) (w : Respects (-q) q B)
    (p : Fintype.card V = 2) (h : V) : (leaf q B).Good h := by
  have z := tight_alt a q
  have x := (vertical_ray K h).same (slide_empty z)
  have y (i : V) (d : i ≠ h) := (horizontal_ray z p d).same (slide_all z)
  refine ⟨Ordinary.of_count (slide_count a) (fun J _ => Layer.under (leaf_exact a w J)) ?_,⟨?_,?_,?_⟩⟩
  · rintro _ (rfl|rfl) <;> simp [p]
  · rintro _ ⟨_,_,e⟩; exact e.plane
  · rintro P ⟨J,j,k⟩
    have t := Layer.unique (leaf_exact a w J) k
    rcases j with rfl|rfl
    · exact ⟨_,x.same t⟩
    have e : ∃ i, i ≠ h := by
      by_contra n
      have q : (univ : Finset V) = {h} := by ext i; simp; by_contra w; exact n ⟨i,w⟩
      have d := congrArg Finset.card q
      simp [p] at d
    obtain ⟨i,d⟩ := e
    exact ⟨_,(y i d).same t⟩
  · intro r n
    by_cases d : r h = 0
    · obtain ⟨i,k⟩ : ∃ i, r i ≠ 0 := by
        by_contra b; exact n (funext fun i => by by_contra z; exact b ⟨i,z⟩)
      have e : i ≠ h := fun m => k (m ▸ d)
      refine ⟨_,⟨univ,Or.inr rfl,leaf_exact a w _⟩,(y i e).tests.mpr ?_⟩
      have b : ({i,h} : Finset V) = univ := eq_of_subset_of_card_le (subset_univ _)
        (by simp [e,p])
      rw [dotProduct,← b,sum_pair e,d,zero_mul,add_zero,stem_cell,if_pos rfl,z.diag,
        add_zero,mul_one]
      exact k
    · exact ⟨_,⟨∅,Or.inl rfl,leaf_exact a w _⟩,x.tests.mpr (by rw [Star.dot_unit]; exact d)⟩

end Table
end FastLDMI.Polar
