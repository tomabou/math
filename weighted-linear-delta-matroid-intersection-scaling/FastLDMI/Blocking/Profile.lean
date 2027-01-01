import FastLDMI.Blocking.Messages

/-!
Conservation of the doubled levels at a shell. Each retained right
position contributes twice the number of real pairs it represents
to the increased endpoint sum. This applies to the root as well.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


section Bilinear
variable {U : Type} [Fintype U] {A : Mat U K} {v w : U → K}

theorem witness (h : contact A v w ≠ 0) :
    ∃ x y, v x ≠ 0 ∧ w y ≠ 0 ∧ Edge A x y := by
  obtain ⟨i,_,a⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i',m⟩ := mul_ne_zero_iff.mp a
  obtain ⟨j,_,b⟩ := exists_ne_zero_of_sum_ne_zero m
  obtain ⟨e,j'⟩ := mul_ne_zero_iff.mp b
  exact ⟨i,j,i',j',e⟩

theorem contact_eq {B : Mat U K} (e : ∀ i j, v i ≠ 0 → w j ≠ 0 → A i j = B i j) :
    contact A v w = contact B v w := by
  refine sum_congr rfl fun i _ => ?_
  by_cases m : v i = 0
  · rw [m,zero_mul,zero_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases n : w j = 0
  · rw [n,mul_zero,mul_zero]
  rw [e i j m n]

end Bilinear

theorem Rows.graded (r : Rows M F d P u) (f : Focus M F d P H) :
    Graded (pull (tightTable F d) (u s)) (floorSet F P H t s)
      (2 * F.atCut d H) (shifted F d P s) := by
  intro x m y n e
  obtain ⟨_,k,b⟩ := floor_mem.mp m
  obtain ⟨_,q,c⟩ := floor_mem.mp n
  have ne : x ≠ y := by
    rintro rfl
    exact e ((pull_alt (tight_alt r.valid) _).diag _)
  obtain ⟨i,j,h,w,a⟩ := witness e
  rw [← r.location k _ _ h,← r.location q _ _ w,
    ← f.joint b c k q ne (r.supports k _ _ h) (r.supports q _ _ w)]
  exact (tight_edge.mp a).2

theorem Focus.gain (f : Focus M F d P H) (m : x ∈ engaged F P H s) :
    shifted F d P s x + shifted F d P s (leftOf x) =
      2*F.atCut d H + 2*weight P s x := by
  obtain ⟨q,v⟩ := engaged_mem.mp m
  obtain ⟨_,r,b,a⟩ := present_mem.mp q
  rcases r.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · have u := f.pair (b := i) v ((f.real i).mpr a)
    change _ + shifted F d P s (fst i) = _
    rw [shifted_plain _ _ _ _ (by simp [Aux,snd,tip]),
      shifted_plain _ _ _ _ (by simp [Aux,fst,tip]),
      weight_real a,if_pos (mem_snd.mp b)]
    omega
  have z := f.aux v a (mem_tip.mp b)
  change _ + shifted F d P s (bud j) = _
  rw [shifted_tip,shifted_plain _ _ _ _ (by simp [Aux])]
  omega

theorem Focus.centres (f : Focus M F d P H) (t : Finset T) (s : Finset I) :
    ∑ x ∈ floorSet F P H t s, centre (2 * F.atCut d H) (shifted F d P s) x =
      (∑ x ∈ dais H t, centre (2 * F.atCut d H) (shifted F d P s) x) +
      4 * ∑ x ∈ engaged F P H s, (weight P s x:ℤ) := by
  rw [f.floor]
  suffices ∀ U ⊆ engaged F P H s,
      ∑ x ∈ arena H t U, centre (2 * F.atCut d H) (shifted F d P s) x =
      (∑ x ∈ dais H t, centre (2 * F.atCut d H) (shifted F d P s) x) +
      4 * ∑ x ∈ U, (weight P s x:ℤ) from this _ Subset.rfl
  intro U h
  induction U using Finset.induction_on with
  | empty => simp [arena]
  | @insert x U n ih =>
    obtain ⟨m,q⟩ := insert_subset_iff.mp h
    have r := (present_mem.mp (engaged_mem.mp m).1).2.1
    rw [arena_insert,sum_union (f.free m q n),doublet,sum_pair (r.apart r).symm,
      ih q,sum_insert n]
    have := f.gain m
    unfold centre
    omega

theorem Focus.shell_sum (f : Focus M F d P H) (h : ExistsCut F H) (w : splits H a)
    (t : Finset T) (s : Finset I) :
    ∑ x ∈ floorSet F P H t s, centre (2 * F.atCut d H) (shifted F d P s) x =
      2 * F.level d (tip a) - 2 * F.atCut d H + 2 * (2 * (s ∩ realSet H).card : ℤ) := by
  have n : tip a ∉ engaged F P H s := fun e => w.2 (engaged_mem.mp e).2
  rw [f.centres,split_dais f h w,sum_singleton,centre,shifted_tip,
    ← f.pairs,f.isolate h w,sum_insert n,Nat.cast_add,Nat.cast_sum]
  ring

theorem Focus.root_sum (f : Focus M F d P univ) (t : Finset T) (s : Finset I) :
    ∑ x ∈ floorSet F P univ t s, centre (2 * F.atCut d univ) (shifted F d P s) x =
      -(2 * (d:ℤ)) * t.card + 4 * s.card := by
  have eq : engaged F P univ s = present F P univ s := by ext; simp
  have r : realSet (univ : Finset (V T I R)) = univ := by ext; simp [real_mem]
  rw [f.centres,eq,← Nat.cast_sum,f.pairs,r,inter_univ,root_dais,root_time f.valid]
  have e (x : V T I R) (m : x ∈ t.image root) :
      centre (2 * (d:ℤ)) (shifted F d P s) x = -(2 * (d:ℤ)) := by
    obtain ⟨i,a,rfl⟩ := mem_image.mp m
    rw [centre,shifted_plain _ _ _ _ (by simp [Aux,root,tip]),f.valid.root_level]
    ring
  rw [sum_congr rfl e,sum_const,card_image_of_injective _ (by
    intro i j
    simp [root])]
  simp only [nsmul_eq_mul]
  ring

theorem Rows.short (r : Rows M F d P u) (f : Focus M F d P univ)
    (z : Reg (pull (tightTable F d) (u s)) (floorSet F P univ t s)) :
    t.card*d = 2*s.card := by
  have e := (r.graded f).sum (pull_alt (tight_alt r.valid) _) z
  rw [f.root_sum] at e
  have eq : (t.card:ℤ)*d = 2*s.card := by
    rw [neg_mul,mul_assoc,mul_comm (d:ℤ)] at e
    omega
  exact_mod_cast eq

theorem Rows.output_level (r : Rows M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a) (m : answer F d P u H s i ≠ 0) :
    F.level d i = F.level d (tip a) + 2 * (s ∩ realSet H).card := by
  obtain ⟨x,k,n⟩ := exists_ne_zero_of_sum_ne_zero (clip_ne m).2
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp n
  rw [r.location (floor_mem.mp k).2.1 _ _ c]
  exact (r.graded f).cof_grade (pull_alt (tight_alt r.valid) _) (f.shell_sum h w ∅ s) b

theorem Rows.output_visible (r : Rows M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a) (b : 0 < (s ∩ realSet H).card)
    (m : answer F d P u H s i ≠ 0) : ¬Aux i := by
  intro e
  have out : guardOf i ∉ H := fun l => (clip_ne m).1 ⟨e,l⟩
  have v := (split_eq (h.proper f.valid) w _ (r.inside_answer f m)).mp out
  have q := r.output_level f h w m
  rw [v] at q
  omega

end
end FastLDMI.Blocking.Regions
