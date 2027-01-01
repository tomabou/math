import FastLDMI.Hunt.Partial

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

def small (D : Data V K) (C : Finset V) (h : V) := C.filter fun j => D.hub j ≠ h

def visits (D : Data V K) (s : State V K) (C : Finset V) :=
  (C.image s.tag).card + ((C ∩ s.asleep).image D.hub).card

theorem View.visits (w : View s t) (D : Data V K) (C : Finset V) :
    visits D s C = visits D t C := by simp only [Hunt.visits,State.asleep,w.tag,w.mode]

theorem start_visits (D : Data V K) (C : Finset V) (h : V) :
    visits D (initial D) C ≤ 2 * ((small D C h).card + 1) := by
  have g : C.image D.hub ⊆ insert h ((small D C h).image D.hub) := by
    intro j p
    obtain ⟨i,e,rfl⟩ := mem_image.mp p
    by_cases z : D.hub i = h
    · exact mem_insert.mpr (.inl z)
    · exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨e,z⟩)))
  have n : (C.image D.hub).card ≤ (small D C h).card + 1 :=
    (card_le_card g).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have m := card_le_card (image_mono (inter_subset_left (s₁ := C) (s₂ := (initial D).asleep))
    (f := D.hub))
  unfold visits; change (C.image D.hub).card + _ ≤ _
  omega

theorem wake_visits (r : Range D C) (v : s.Valid M) (x : s.starts i) :
    visits D (s.wake D i) C < visits D s C := by
  let t := s.wake D i
  have l : C.image t.tag ⊆ (C.image s.tag).image t.tag := by
    intro y hy
    obtain ⟨j,p,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s.tag j,mem_image_of_mem _ p,(v.wake_tag x).mpr (v.shape.fix _)⟩
  have d : (C ∩ t.asleep).image D.hub ⊂ (C ∩ s.asleep).image D.hub := by
    refine ⟨image_mono D.hub ?_,?_⟩
    · intro j p
      obtain ⟨y,z⟩ := mem_inter.mp p
      exact mem_inter.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,v.wake_live x (mem_filter.mp z).2⟩⟩
    · intro bad
      have g : i ∈ C ∩ s.asleep := mem_inter.mpr
        ⟨r.start v x,mem_filter.mpr ⟨mem_univ _,x.1⟩⟩
      obtain ⟨j,p,e⟩ := mem_image.mp (bad (mem_image_of_mem _ g))
      have f := (mem_filter.mp (mem_inter.mp p).2).2
      change (s.wake D i).mode j = .off at f
      rw [(v.new_state e).2,State.kindOf] at f; split at f <;> contradiction
  exact Nat.add_lt_add_of_le_of_lt ((card_le_card l).trans card_image_le) (card_lt_card d)

theorem merge_visits (D : Data V K) (u : Local s C) (x : s.active i) (y : s.active j)
    (e : s.tag i ≠ s.tag j) :
    visits D (s.merge i j) C < visits D s C := by
  have l : C.image (s.merge i j).tag ⊂ C.image s.tag := by
    constructor
    · intro a ha
      obtain ⟨k,p,rfl⟩ := mem_image.mp ha
      simp only [State.merge,State.join]
      split
      · exact mem_image_of_mem _ (u.live y)
      · exact mem_image_of_mem _ p
    · intro bad
      obtain ⟨k,_,d⟩ := mem_image.mp (bad (mem_image_of_mem _ (u.live x)))
      simp only [State.merge,State.join] at d
      split at d
      · exact e d.symm
      · contradiction
  have d : C ∩ (s.merge i j).asleep ⊆ C ∩ s.asleep := by
    intro j p
    obtain ⟨y,z⟩ := mem_inter.mp p
    exact mem_inter.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,State.merge_off (mem_filter.mp z).2⟩⟩
  exact Nat.add_lt_add_of_lt_of_le (card_lt_card l) (card_le_card (image_mono D.hub d))

theorem resolve_visits (v : s.Valid M) (u : Local s C) (x : s.waits D i)
    (g : s.earliest D i a) : visits D (s.resolve i a) C < visits D s C := by
  obtain ⟨j,k,p,l,n,d⟩ := resolve_parts v x.2 g
  rw [d]; exact merge_visits D u p l n


end
end FastLDMI.Hunt
