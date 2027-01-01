import FastLDMI.Forest.Grow

/-!
# Joining disjoint tables

Tightness of the aggregate budget forces tightness in every child,
with the same physical support. This implication also handles empty
parts and prescribed terminals.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar.Table
open Bundle
abbrev Tables {V I : Type} (g : V → I) (K : Type) := ∀ i, Table (Part g i) K
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {g : V → I} {T : Tables g K} {P : Rep V K} {J : Finset V} {R : Family g K}

def join (g : V → I) (T : Tables g K) : Table V K where
  legal J := ∀ i, (T i).legal (cut g i J)
  fee J := ∑ i, (T i).fee (cut g i J)
  q := joinV g (fun i => (T i).q)
  map := weave g (fun i => (T i).map)

@[simp] theorem join_q (g : V → I) (T : Tables g K) (i : I) :
    atV g i (join g T).q = (T i).q := atV_joinV g (fun j => (T j).q) i

theorem join_cap (g : V → I) (T : Tables g K) (J : Finset V) :
    (join g T).cap J = ∑ i, (T i).cap (cut g i J) := by
  rw [cap,Bundle.sum g (join g T).q]
  simp only [join_q,cap,sum_sub_distrib,← mul_sum]
  rfl

theorem join_state (g : V → I) (T : Tables g K) (J : Finset V) :
    Same (direct g (fun i => (T i).state (cut g i J))) ((join g T).state J) :=
  weave_coord g (fun i => (T i).map) J

theorem safe_join (s : ∀ i, (T i).Safe) : (join g T).Safe := by
  refine ⟨weave_iso g (fun i => (s i).iso),fun J j => ?_⟩
  rw [join_cap]
  intro D e
  refine under (P := fun i => (T i).state (cut g i J)) (fun i => ?_) D
    (((join_state _ _ _).test D).mpr e)
  rw [join_q]; exact (s i).bound _ (j i)

theorem ordinary_join (s : ∀ i, (T i).Ordinary) : (join g T).Ordinary := by
  refine ⟨safe_join (fun i => (s i).toSafe),fun {J} j => ?_⟩
  exact (join_state g T J).even (Bundle.even (fun i => (s i).even (j i)))

theorem exact_join (s : ∀ i, (T i).Safe)
    (k : ∀ i, (T i).Exact (cut g i J) (R i)) : (join g T).Exact J (direct g R) := by
  rw [Exact,join_cap]
  refine Layer.change ?_ (join_state g T J) (Same.refl _)
  refine layers g (fun i => (s i).plane _) (fun i => ?_)
  rw [join_q]; exact k i

theorem split_tight (s : ∀ i, (T i).Safe) (j : (join g T).legal J)
    (w : (join g T).Exact J P) :
    ∃ R : Family g K, (∀ i, (T i).Exact (cut g i J) (R i)) ∧ Same (direct g R) P := by
  obtain ⟨D,e⟩ := w.plane.chart
  obtain ⟨f,y⟩ := (Layer.test w _).mp e
  have t := (shows g _ D).mp (((join_state g T J).test _).mpr f)
  have b (i : I) : score (T i).q (cut g i D) ≤ (T i).cap (cut g i J) :=
    (s i).bound _ (j i) _ (t i)
  rw [score_sum g,join_cap] at y
  simp only [join_q] at y
  have z (i : I) : score (T i).q (cut g i D) = (T i).cap (cut g i J) := by
    by_contra bad
    exact (sum_lt_sum (fun i _ => b i)
      ⟨i,mem_univ _,lt_of_le_of_ne (b i) bad⟩).ne y
  have k (i : I) : Peak ((T i).state (cut g i J)) (T i).q (cut g i D) :=
    ⟨t i,by rw [z i]; exact (s i).bound _ (j i)⟩
  let R := fun i => faceAt ((T i).state (cut g i J)) (T i).q (cut g i D)
  have q (i : I) : (T i).Exact (cut g i J) (R i) := by
    have a := (k i).layer ((s i).plane _)
    rw [z] at a; exact a
  exact ⟨R,q,Layer.unique (exact_join s q) w⟩

theorem offers_join (s : ∀ i, (T i).Safe) (p : ∀ i, (T i).offers (R i)) :
    (join g T).offers (direct g R) := by
  choose J j h using p
  refine ⟨paste g J,fun i => ?_,exact_join s (fun i => ?_)⟩
  · rw [cut_paste]; exact j i
  · rw [cut_paste]; exact h i

theorem split_offers (s : ∀ i, (T i).Safe) (p : (join g T).offers P) :
    ∃ R : Family g K, (∀ i, (T i).offers (R i)) ∧ Same (direct g R) P := by
  obtain ⟨J,j,w⟩ := p
  obtain ⟨R,v,y⟩ := split_tight s j w
  exact ⟨R,fun i => ⟨_,j i,v i⟩,y⟩

end FastLDMI.Polar.Table
