import GeneralMatching.Transport.Difference
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! 整数フローの残余循環と最適価格。平行弧にも弧名で対処する。 -/
namespace GM.FlowLP
open Finset
noncomputable section
variable {ι V : Type}

def grad (a b : ι → V) (z : V → ℝ) (i : ι) := z (a i) - z (b i)
def cost (E : Finset ι) (x : ι → ℕ) (c : ι → ℝ) := ∑ i ∈ E, (x i:ℝ) * c i
def Balanced (a b : ι → V) (E : Finset ι) (d : (V → ℝ) → ℝ) (x : ι → ℕ) :=
  ∀ z, cost E x (grad a b z) = d z

structure Optimal (a b : ι → V) (E : Finset ι) (d : (V → ℝ) → ℝ)
    (c : ι → ℝ) (x : ι → ℕ) : Prop where
  bal : Balanced a b E d x
  min : ∀ y, Balanced a b E d y → cost E x c ≤ cost E y c

structure Dual (a b : ι → V) (E : Finset ι) (c : ι → ℝ) (x : ι → ℕ)
    (p : V → ℝ) : Prop where
  le : ∀ i ∈ E, grad a b p i ≤ c i
  eq : ∀ i ∈ E, x i ≠ 0 → grad a b p i = c i

variable {a b : ι → V} {E F : Finset ι} {x y : ι → ℕ} {d : (V → ℝ) → ℝ}
  {c : ι → ℝ} {p : V → ℝ}

theorem cost_eq (h : ∀ i ∈ E, x i ≠ 0 → c i = grad a b p i) :
    cost E x c = cost E x (grad a b p) := by
  apply sum_congr rfl
  intro i hi
  by_cases hz : x i = 0
  · simp [hz]
  · rw [h i hi hz]

theorem Dual.bound (h : Dual a b E c x p) (bal : Balanced a b E d y) :
    d p ≤ cost E y c := by
  rw [← bal p]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.le i hi) (by positivity)

theorem Dual.value (h : Dual a b E c x p) (bal : Balanced a b E d x) :
    cost E x c = d p :=
  (cost_eq (fun i hi ho => (h.eq i hi ho).symm)).trans (bal _)

theorem Dual.optimal (h : Dual a b E c x p) (bal : Balanced a b E d x) :
    Optimal a b E d c x := ⟨bal,fun _ hy => (h.value bal).trans_le (h.bound hy)⟩

theorem Dual.common (h : Dual a b E c x p) (bal : Balanced a b E d x)
    (opt : Optimal a b E d c y) : Dual a b E c y p := by
  have val := le_antisymm ((opt.min _ bal).trans_eq (h.value bal)) (h.bound opt.bal)
  have zero : ∑ i ∈ E, (y i:ℝ)*(c i-grad a b p i) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (val.trans (opt.bal _).symm)
  have each := (sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (y i)) (sub_nonneg.mpr (h.le i hi)))).mp zero
  refine ⟨h.le,fun i hi hn => ?_⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (each i hi)).resolve_left (by exact_mod_cast hn))).symm

variable [DecidableEq ι] {C : Finset (ι × Bool)}

def residual (E : Finset ι) (x : ι → ℕ) :=
  (E ×ˢ (univ : Finset Bool)).filter (fun i => i.2 = true → x i.1 ≠ 0)

def side (a b : ι → V) (e : ι × Bool) := if e.2 then b e.1 else a e.1
def signed (c : ι → ℝ) (e : ι × Bool) := if e.2 then -c e.1 else c e.1
def aug (x : ι → ℕ) (C : Finset (ι × Bool)) (i : ι) :=
  (x i + if (i,false) ∈ C then 1 else 0) - if (i,true) ∈ C then 1 else 0

omit [DecidableEq ι] in
@[simp] theorem mem_res {i : ι} {r : Bool} :
    (i,r) ∈ residual E x ↔ i ∈ E ∧ (r = true → x i ≠ 0) := by
  simp [residual]

theorem aug_cost (hs : C ⊆ residual E x) (c : ι → ℝ) :
    cost E (aug x C) c = cost E x c + ∑ i ∈ C, signed c i := by
  have incl : C ⊆ E ×ˢ (univ : Finset Bool) := hs.trans (filter_subset _ _)
  have eq := sum_ite_mem (E ×ˢ (univ : Finset Bool)) C (signed c)
  rw [inter_eq_right.mpr incl] at eq
  rw [cost,cost,← eq,Finset.sum_product,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hp : (if (i,true) ∈ C then 1 else 0) ≤ x i := by
    split
    · next hi => exact Nat.one_le_of_lt (Nat.pos_of_ne_zero ((mem_res.mp (hs hi)).2 rfl))
    · exact Nat.zero_le _
  unfold aug
  rw [Nat.cast_sub (hp.trans (Nat.le_add_right ..))]
  simp only [signed,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> push_cast <;> ring

theorem aug_balanced (hs : C ⊆ residual E x)
    (hc : Difference.Closed (side a b) (side b a) C) (bal : Balanced a b E d x) :
    Balanced a b E d (aug x C) := by
  intro z
  have he : signed (grad a b z) = grad (side a b) (side b a) z := by
    funext i
    unfold signed grad side
    split <;> simp
  rw [aug_cost hs,bal,he]
  exact add_eq_left.mpr (hc z)

theorem Optimal.price (h : Optimal a b E d c x) : ∃ p, Dual a b E c x p := by
  rcases Difference.alternative (side a b) (side b a) (signed c) (residual E x) with
      ⟨p,hp⟩|⟨C,hs,hc,neg⟩
  · have fwd (i) (hi : i ∈ E) : grad a b p i ≤ c i :=
      hp (i,false) (mem_res.mpr ⟨hi,by simp⟩)
    refine ⟨p,fwd,fun i hi hn => le_antisymm (fwd i hi) ?_⟩
    have rev := hp (i,true) (mem_res.mpr ⟨hi,fun _ => hn⟩)
    simpa only [side,signed,if_true,neg_sub,neg_neg,grad] using neg_le_neg rev
  · have H := h.min _ (aug_balanced hs hc h.bal)
    rw [aug_cost hs] at H
    exact (not_lt_of_ge H (add_lt_of_neg_right _ neg)).elim

theorem choose_bounded {U : ℕ} (ok : ∃ x, Balanced a b E d x)
    (cap : ∀ x, Balanced a b E d x → ∀ i ∈ E, x i ≤ U) (c : ι → ℝ) :
    ∃ x p, Balanced a b E d x ∧ Dual a b E c x p := by
  classical
  let lift (y : ↥E → Fin (U+1)) (i : ι) : ℕ := if h : i ∈ E then y ⟨i,h⟩ else 0
  let T := univ.filter (fun y => Balanced a b E d (lift y))
  have cover (x : ι → ℕ) (hx : Balanced a b E d x) : ∃ y ∈ T, cost E (lift y) c = cost E x c := by
    let y : ↥E → Fin (U+1) := fun i => ⟨x i, Nat.lt_succ_of_le (cap x hx i i.2)⟩
    have eq (w : ι → ℝ) : cost E (lift y) w = cost E x w := by
      exact sum_congr rfl (fun i hi => by simp [lift, y, hi])
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,fun z => (eq _).trans (hx z)⟩,eq c⟩
  obtain ⟨x,hx⟩ := ok
  obtain ⟨y,hy,_⟩ := cover x hx
  obtain ⟨z,hz,best⟩ := exists_min_image T (fun i => cost E (lift i) c) ⟨y,hy⟩
  have opt : Optimal a b E d c (lift z) := by
    refine ⟨(mem_filter.mp hz).2,fun w hw => ?_⟩
    obtain ⟨u,hu,eq⟩ := cover w hw
    exact (best u hu).trans_eq eq
  obtain ⟨p,hp⟩ := opt.price
  exact ⟨_,p,opt.bal,hp⟩

end
end GM.FlowLP
