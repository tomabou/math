import NR15.DP.Preserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

def Solo (A : Columns F) (D : Finset ℕ) : Prop :=
  ∀ x, (∀ j ∈ D, read D x (A j) = 0) → Vanish D x

def adjust (D : Finset ℕ) (Y : Columns F) (x : Col F) (k : ℕ) : F :=
  x k + ∑ j ∈ D, x j * Y j k

def rotate (P : Finset ℕ) (Y : Columns F) (c : Col F) (k : ℕ) := act P k (Y k) c

theorem adjust_form (h : Disjoint P D) (Y : Columns F) (x c : Col F) :
    read (P ∪ D) x c = read P (adjust D Y x) c + read D x (rotate P Y c) := by
  unfold read rotate act adjust
  simp only [read,sum_union h,add_mul,sum_add_distrib,sum_mul,mul_sub,sum_sub_distrib,mul_sum,
    mul_assoc]
  rw [sum_comm (s:=P) (t:=D)]
  ring

theorem Pair.enlarge (h : Pair V A a b P) (d : Disjoint P D) (dv : D ⊆ V)
    {Y : Columns F} (u : ∀ j ∈ D, Project V A a b P j (Y j))
    (hd : Solo (rotate P Y ∘ A) D) : Pair V A a b (P ∪ D) := by
  have sd : (P ∪ D) \ V = P \ V := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun e => ⟨e.1.resolve_right (fun r => e.2 (dv r)),e.2⟩,
      fun e => ⟨Or.inl e.1,e.2⟩⟩
  refine ⟨by rw [sd,h.two],?_⟩
  intro x z f g
  have eq (c : Col F) (w : ∀ i ∈ D, read P (Y i) c = c i) :
      read (P ∪ D) x c = read P (adjust D Y x) c := by
    have v : Vanish D (rotate P Y c) :=
      fun j hj => sub_eq_zero.mpr (w _ hj).symm
    rw [adjust_form d Y,v.right,add_zero]
  have p := h.inject (adjust D Y x) (by
    intro j hj
    rw [← eq _ (fun i hi => (u i hi).transit _ hj)]
    exact z _ (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩))
    ((eq _ (fun i hi => (u i hi).first)).symm.trans f)
    ((eq _ (fun i hi => (u i hi).second)).symm.trans g)
  have r : Vanish D x := by
    apply hd
    intro j hj
    have e := z j (mem_inter.mpr ⟨mem_union_right _ hj,dv hj⟩)
    rw [adjust_form d Y,p.left,zero_add] at e
    exact e
  intro i hi
  rcases mem_union.mp hi with hp|hv
  · have e := p i hp
    rwa [adjust,sum_eq_zero (fun j hj => by rw [r _ hj,zero_mul]),add_zero] at e
  exact r i hv

theorem Best.no_extra (h : Best R (Pair V A a b) P) (sub : D ⊆ R \ P) (dv : D ⊆ V)
    {Y : Columns F} (u : ∀ j ∈ D, Project V A a b P j (Y j))
    (hd : Solo (rotate P Y ∘ A) D) : D = ∅ := by
  have d : Disjoint P D := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (sub hj)).2 hi
  have k := h.top _ (union_subset h.sub (sub.trans sdiff_subset)) (h.ok.enlarge d dv u hd)
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨j,p,n,_⟩ := k i (mem_union_right _ hi) (mem_sdiff.mp (sub hi)).2
  exact n (mem_union_left _ p)

def living (R V : Finset ℕ) (A : Columns F) (a b : Col F) (P : Finset ℕ) :
    Finset ℕ := by classical exact R.filter (Reach R V A a b P)

theorem mem_living : i ∈ living R V A a b P ↔ Reach R V A a b P i := by
  classical
  rw [living,mem_filter]
  exact ⟨And.right,fun w => ⟨w.row.1,w⟩⟩

theorem living_sub : living R V A a b P ⊆ R \ P := by
  intro j hj
  exact mem_sdiff.mpr (mem_living.mp hj).row

theorem Best.residual (h : Best R (Pair V A a b) P) (g : Triangle R V A)
    (l : Alive R V A) (ord : Ordered R V) {Y : Columns F}
    (u : ∀ j ∈ R \ P, Project V A a b P j (Y j)) :
    let S := living R V A a b P
    let B := rotate P Y ∘ A
    Triangle S (V ∩ S) B ∧ Alive S (V ∩ S) B ∧ Ordered S (V ∩ S) := by
  intro S B
  refine ⟨?_,?_,?_⟩
  · intro j hj i hi ji
    exact (h.forward g l ord).stays_zero h.sub (mem_living.mp hi) (u _ (living_sub hi))
      (fun k hk ik => g _ (mem_inter.mp hj).1 _ hk (ji.trans ik))
  · intro j hj
    have w := mem_living.mp (mem_inter.mp hj).2
    cases w with
    | source _ _ hv => exact False.elim (hv (mem_inter.mp hj).1)
    | @next k _ x hk _ _ _ p e =>
      refine ⟨k,mem_living.mpr hk,?_⟩
      exact ((u k (mem_sdiff.mpr hk.row)).act_eq h.ok p (A j)).trans_ne e
  · intro i hi n j hj
    exact ord i (mem_living.mp hi).row.1 (fun r => n (mem_inter.mpr ⟨r,hi⟩))
      j (mem_inter.mp hj).1

end NR15.DP
