import Rank2.Large.Order
import Rank2.Large.Allowed

/-! Scanning nonzero rows and columns of an inverse panel, and
masking the rows allowed in a local basis. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Scheme
open Matrix Submodule Finset Module Elim Code Run Flow

variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [Fintype I] [Online.Address I]
    [DecidableEq E] [DecidableEq I] {g : Gauge K} {Q : Matrix I E K}
    {n H G w b j : ℕ} {m : Scheme n w H G} {W : Wire} {x : W K}

def nonzeroRows : Flow (Mat I E) (Mat I E) (Finset I) :=
  (collectAll fun i => anyAll fun j => Tests.neg (.isZero (get .arg i j))).map List.toFinset

def nonzeroCols : Flow (Mat I E) (Mat I E) (Finset E) :=
  (collectAll fun j => anyAll fun i => Tests.neg (.isZero (get .arg i j))).map List.toFinset

theorem fee_scan (m : Scheme n w H G) {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    u * (v * 9 + 3) ≤ w := by
  apply le_trans _ m.area
  have ht : n ≤ n*n := Nat.le_mul_of_pos_right _ m.pos
  calc
    _ ≤ n*(n*9+3) := Nat.mul_le_mul hu (Nat.add_le_add_right (Nat.mul_le_mul_right _ hv) _)
    _ ≤ _ := by rw [Nat.mul_add,← Nat.mul_assoc]; omega

omit [DecidableEq E] in
theorem nonzeroRows_ok (m : Scheme n w H G) (g : Gauge K) (Q : Matrix I E K)
    (hi : Fintype.card I ≤ n) (he : Fintype.card E ≤ n) :
    Flow.Holds nonzeroRows (height g) Q Q (pinSet Q) w 0 := by
  have h₀ : Reads g Code.arg Q Q 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hp (i : I) : Tests (anyAll fun j => Tests.neg (.isZero (get Code.arg i j)))
      (height g) Q (i ∈ pinSet Q) (Fintype.card E*9+1) 0 := by
    apply (anyAll_spec (fun j => (Tests.zero (get_meets i j h₀)).not)).iff
    rw [mem_pinSet]
    exact ⟨fun ⟨j,hj⟩ he => hj (congrFun he j),
      fun hn => by by_contra! hh; exact hn (funext hh)⟩
  have hr := (collectAll_spec hp).map List.toFinset
  rw [orderedPart_finset] at hr
  exact Holds.weaken hr (m.fee_scan hi he) le_rfl

omit [DecidableEq I] in
theorem nonzeroCols_ok (m : Scheme n w H G) (g : Gauge K) (Q : Matrix I E K)
    (hi : Fintype.card I ≤ n) (he : Fintype.card E ≤ n) :
    Flow.Holds nonzeroCols (height g) Q Q (pinSet Qᵀ) w 0 := by
  have h₀ : Reads g Code.arg Q Q 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hp (j : E) : Tests (anyAll fun i => Tests.neg (.isZero (get Code.arg i j)))
      (height g) Q (j ∈ pinSet Qᵀ) (Fintype.card I*9+1) 0 := by
    apply (anyAll_spec (fun i => (Tests.zero (get_meets i j h₀)).not)).iff
    rw [mem_pinSet]
    exact ⟨fun ⟨i,hi⟩ he => hi (congrFun he i),
      fun hn => by by_contra! hh; exact hn (funext hh)⟩
  have hr := (collectAll_spec hp).map List.toFinset
  rw [orderedPart_finset] at hr
  exact Holds.weaken hr (m.fee_scan he hi) le_rfl

def restoreRows : List E → Code (Mat E I) (Mat E I)
  | [] => matrix (fun _ _ => .lit false)
  | i::l => .write (restoreRows l) (.addr i) (.atIdx .arg i)

def masking (D : Finset E) : Code (Mat E I) (Mat E I) :=
  restoreRows (Online.ordered D)

omit [DecidableEq I] [Online.Address E] [Online.Address I] in
theorem restoreRows_ok (g : Gauge K) (A : Matrix E I K) (l : List E) :
    Reads g (restoreRows l) A (allow l.toFinset A)
      (matCost (Fintype.card E) (Fintype.card I) 1 + l.length*4) 2 := by
  induction l with
  | nil =>
    simp only [restoreRows,List.toFinset_nil,List.length_nil,zero_mul,add_zero]
    apply matrix_meets
    intro i j
    rw [allow_no (notMem_empty _)]
    exact ⟨rfl,le_rfl,height_zero g⟩
  | cons i l ih =>
    have hu : (fun t j => allow (i :: l).toFinset A t j) =
        Function.update (fun i j => allow l.toFinset A i j) i (A i) := by
      ext t j
      by_cases ht : t = i
      · subst t; simp [allow]
      · simp [allow,ht]
    unfold Reads at ih ⊢
    rw [hu,restoreRows,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    simp only [Code.run,Code.atIdx,Run.bind,Run.pure,Run.step,Meets,
      ih.1,Nat.max_zero,zero_add,zero_max,true_and]
    exact ⟨Nat.add_le_add_right ih.2.1 4,ih.2.2⟩

omit [DecidableEq I] [Online.Address I] in
theorem masking_ok (m : Scheme n w H G) (g : Gauge K) (A : Matrix E I K)
    (D : Finset E) (he : Fintype.card E ≤ n) (hi : Fintype.card I ≤ n) :
    Reads g (masking D) A (allow D A) w 2 := by
  have hh := restoreRows_ok g A (Online.ordered D)
  rw [Online.length_ordered,Online.ordered_toFinset] at hh
  refine hh.weaken (le_trans ?_ m.area) le_rfl
  have hd := (card_le_univ D).trans he
  have hu := Nat.mul_le_mul he hi
  have hv : n ≤ n*n := Nat.le_mul_of_pos_right _ m.pos
  unfold matCost
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega

omit [DecidableEq I] [Online.Address I] in
theorem Done.mask {A : Matrix E I K} {p : Code W (Mat E I)}
    (ha : m.Done g b x p A j) (D : Finset E) (he : Fintype.card E ≤ n)
    (hi : Fintype.card I ≤ n) :
    m.Done g b x (p.seq (masking D)) (allow D A) (j+1) := by
  have hr := Code.seq_meets ha.expr.1 (m.masking_ok g A D he hi)
  have hb : max (roof n H G b j) 2 ≤ roof n H G b (j+1) := by rw [roof,raiseH]; omega
  refine ⟨hr.weaken (by rw [Nat.succ_mul]) hb,?_⟩
  intro i l
  by_cases h : i ∈ D
  · rw [allow_yes h]
    exact (ha.expr.2 i l).trans ((le_max_left _ _).trans hb)
  · rw [allow_no h]
    exact (height_zero g).trans ((le_max_right _ _).trans hb)

end Rank2.Large.Scheme
