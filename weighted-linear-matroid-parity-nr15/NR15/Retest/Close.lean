import NR15.Retest.Device

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}

theorem Interval.size (v : Interval S B w n lo hi) : S.card ≤ n := by
  have f := card_le_card v.within
  rw [Nat.card_Ico] at f
  exact f.trans ((Nat.sub_le _ _).trans v.stop)

theorem Interval.weight (v : Interval S B w n lo hi) :
    load S w ≤ 4*(n*n) := by
  refine (load_const v.cut).trans ((Nat.mul_le_mul_right (4*n) v.size).trans ?_)
  exact le_of_eq (by ring)

def count (S : Finset ℕ) (L w : Mem ℕ) (t : ℕ) (p : Mem ℕ) :=
  load (rest S L) (want w t p)

theorem count_le : count S L w t p ≤ load (rest S L) w :=
  sum_le_sum fun _ _ => min_le_left ..
theorem count_all : count S L w t p ≤ load S (want w t p) :=
  load_mono (filter_subset ..)

def played (n M u v : ℕ) := ((n + M : ℕ) : ℝ) * (↑(u+v)+1 : ℝ) + 1

theorem close (D : DAG S H w (R.edge x)) (ht : 0 < t)
    (I : Interval S B w n lo hi) (G : Good S o L)
    (r : Results S w (R.edge x) hit o) (s : Trail S w (R.edge x) t p)
    (g : Supplied S w (R.edge x) hit t p L (A.value y))
    (v : count S L w t p ≤ M) :
    ∃ K, play R A (card n lo hi B w x y t p L) (hi,0,K)
      (played n M (R.width x) (A.width y)) ∧
      Good S o K ∧ rest S K ⊆ rest S L ∧ Exhaust S w t p K ∧ Read S w (R.edge x) hit t p K := by
  have h₀ : Cut S o w (R.edge x) hit t p L L lo :=
    ⟨G,fun i z l => False.elim (l.not_ge (mem_Ico.mp (I.within z)).1),fun _ _ => rfl,Subset.rfl⟩
  obtain ⟨f,k,z,l,y₀⟩ := h₀.dig D ht r s g I.opened I.order
  have u : rest S L ⊆ S := filter_subset ..
  rw [billAt,load_marked (u.trans I.within) (fun _ _ => rfl)] at l
  change k ≤ count S L w t p + (hi-lo) at l
  have l₀ := I.stop
  refine ⟨f,⟨k,z.lift,decide_eq_false (lt_irrefl _),?_,?_⟩,y₀.complete I⟩
  · have : count S L w t p ≤ 4*(n*n) := count_le.trans ((load_mono u).trans I.weight)
    change k ≤ fuel n;unfold fuel;rw [mul_assoc];omega
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ n+M by omega))
    (by positivity)) _

theorem Trail.last (D : DAG S H w e) : Trail S w e 1 w := by
  intro i h k l v
  rw [one_mul]

theorem Exhaust.final (r : Exhaust S w 1 w L) : rest S L = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j v
  exact r _ (mem_filter.mp v).1 (by rw [one_mul]) (mem_filter.mp v).2


end NR15.Sponsor
