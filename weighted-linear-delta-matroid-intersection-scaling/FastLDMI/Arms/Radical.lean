import FastLDMI.Arms.Compile

/-! # The kernel on a singular even set has at least two directions

All columns are zero extended. No rank or field-size assumptions are
used. These derived vectors serve as mathematical witnesses only.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {B : Matrix V V K}
  {s t : Finset V} {f r x y : V → K}

structure Broken (B : Matrix V V K) (s : Finset V) : Prop where
  alt : Alt B
  even : s.card % 2 = 0
  singular : ¬ Reg B s

def flat (B : Matrix V V K) (s : Finset V) (f x : V → K) :=
  Null B s x ∧ f ⬝ᵥ x = 0

omit [DecidableEq V] in
theorem flat.sub (a : flat B s f x) (b : flat B s f y) (c : K) :
    flat B s f (x - c • y) := by
  refine ⟨a.1.adjust b.1 c,?_⟩
  rw [dotProduct_sub,dotProduct_smul,a.2,b.2,smul_zero,sub_zero]

omit [DecidableEq V] in
theorem null_linear (a : Null B s x) (b : Null B s y) (c d : K) :
    Null B s (c • x + d • y) := by
  refine ⟨fun i n => ?_,fun i n => ?_⟩
  · simp [a.1 i n,b.1 i n]
  change (B *ᵥ _) i = _
  rw [mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  change c • mv B x i + d • mv B y i = 0
  rw [a.2 i n,b.2 i n,smul_zero,smul_zero,add_zero]

theorem Broken.no_hole (b : Broken B s) (a : Hole B s x) : False := by
  obtain ⟨i,k⟩ := a.nz
  have m : i ∈ s := by by_contra h; exact k (a.null.1 i h)
  have e := ((a.reg_erase b.alt m).mpr k).even b.alt
  rw [card_erase_of_mem m] at e
  have := card_pos.mpr (show s.Nonempty from ⟨i,m⟩)
  have := b.even
  omega

omit [DecidableEq V] in
theorem Broken.nonzero (b : Broken B s) : ∃ x, Null B s x ∧ x ≠ 0 := by
  by_contra! no
  exact b.singular fun _ h => fun i => congrFun (no _ h) i

theorem Broken.pole (b : Broken B s) (f : V → K) : ∃ x, flat B s f x ∧ x ≠ 0 := by
  obtain ⟨x,h,n⟩ := b.nonzero
  by_cases z : f ⬝ᵥ x = 0
  · exact ⟨x,⟨h,z⟩,n⟩
  by_contra! no
  apply b.no_hole (x := x)
  refine ⟨h,?_,?_⟩
  · by_contra! a; exact n (funext a)
  intro y m
  let c := (f ⬝ᵥ y) / (f ⬝ᵥ x)
  have d : flat B s f (y - c • x) := by
    refine ⟨m.adjust h c,?_⟩
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ z,sub_self]
  exact ⟨c,fun i => congrFun (sub_eq_zero.mp (no _ d)) i⟩

theorem Broken.detect (b : Broken B s) (a : ∀ y, flat B s f y → ∃ k : K, y = k • x)
    (h : flat B s f x) (n : x ≠ 0) : ∃ y, Null B s y ∧ f ⬝ᵥ y ≠ 0 := by
  by_contra! no
  apply b.no_hole (x := x)
  refine ⟨h.1,?_,?_⟩
  · by_contra! t; exact n (funext t)
  intro y m
  obtain ⟨k,u⟩ := a y ⟨m,no y m⟩
  exact ⟨k,fun i => congrFun u i⟩

omit [DecidableEq V] in
theorem support_dot {v w : V → K} (h : Supp s x) (e : ∀ i ∈ s, v i = w i) :
    x ⬝ᵥ v = x ⬝ᵥ w := by
  rw [dotProduct,dotProduct]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ s
  · rw [e i m]
  rw [h i m,zero_mul,zero_mul]

omit [DecidableEq V] in
theorem functional {z : V → K} {a b : K}
    (alt : Alt B) (hy : Null B s y) (hz : Supp s z)
    (e : ∀ i ∈ s, (B *ᵥ z) i = (a • f + b • r) i) :
    a * (f ⬝ᵥ y) + b * (r ⬝ᵥ y) = 0 := by
  have n : z ⬝ᵥ B *ᵥ y = 0 :=
    (support_dot hz (w := 0) (fun i m => hy.2 i m)).trans (dotProduct_zero _)
  rw [← smul_eq_mul,← smul_eq_mul,← smul_dotProduct,← smul_dotProduct,
    ← add_dotProduct,dotProduct_comm,← support_dot hy.1 e,Star.alternate alt,n,neg_zero]

end FastLDMI.Arms
