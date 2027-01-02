import NR15.Tier.Regular
import NR15.Tier.Response

/-!
A padded ordinary kernel. A row witness works by adding its test
column to the represented family.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active
variable {F R I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : I × Bool → R → F} {s : Label I} {x y : Space F R I} {u : R → F}

structure Null (A : I × Bool → R → F) (s : Label I) (x : Space F R I) : Prop where
  dual : Vanish A s x.1
  sparse : Sparse s x.2
  primal : extend A x.2 = 0

omit [DecidableEq I] in
theorem Null.sub (h : Null A s x) (q : Null A s y) (t : F) : Null A s (x - t • y) := by
  constructor
  · intro i hi b
    simp [h.dual i hi b,q.dual i hi b]
  · intro i hi b
    simp [h.sparse i hi b,q.sparse i hi b]
  · simp [h.primal,q.primal]

omit [DecidableEq I] in
theorem line_of_detect (h : Null A s x) (d : Dual F (Space F R I)) (n : d x ≠ 0)
    (detect : ∀ y, Null A s y → d y = 0 → y = 0) : Line F (Null A s) x := by
  refine ⟨fun z => n (by rw [z,map_zero]),h,?_⟩
  intro y hy
  let t := d y / d x
  refine ⟨t,sub_eq_zero.mp (detect _ (hy.sub h t) ?_)⟩
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]

omit [DecidableEq I] in
theorem detect_of_line (h : Line F (Null A s) x) (d : Dual F (Space F R I)) (n : d x ≠ 0)
    (hy : Null A s y) (z : d y = 0) : y = 0 := by
  obtain ⟨t,rfl⟩ := h.gen y hy
  rw [map_smul,smul_eq_mul] at z
  rw [(mul_eq_zero.mp z).resolve_right n,zero_smul]

omit [DecidableEq I] in
theorem eval_eq_zero {d : Dual F (R → F)} {v : I × Bool → F}
    (h : Vanish A s d) (q : Sparse s v) : d (extend A v) = 0 := by
  change d (∑ i, v i • A i) = 0
  rw [map_sum]
  apply sum_eq_zero
  rintro ⟨i,b⟩ _
  by_cases e : i ∈ s
  · simp [h i e b]
  · simp [q i e b]

theorem vector_null [Fintype R] (A : I × Bool → R → F) (s : Label I) : Null A s (vector A s) :=
  ⟨fun _ hi b => row_kill A s hi b,fun i n b => outside A s i n b,
    LinearMap.mem_ker.mp (column_mem A s)⟩

omit [DecidableEq I] in
theorem Frame.row_test (h : Frame A s u) (q : Null A s x) (n : x.1 u ≠ 0) :
    Line F (Null A s) x := by
  apply line_of_detect q (functional u) n
  intro y hy e
  exact Prod.ext (h.dual _ hy.dual e) (h.primal _ hy.sparse 0
    (by rw [zero_smul,zero_add,hy.primal])).2

omit [DecidableEq I] in
theorem row_test_frame (h : Line F (Null A s) x) (n : x.1 u ≠ 0) : Frame A s u := by
  have z {y : Space F R I} := detect_of_line h (functional u) n (y := y)
  constructor
  · intro d v e
    have a : Null A s (d,0) := ⟨v,fun _ _ _ => rfl,map_zero _⟩
    exact congrArg Prod.fst (z a e)
  · intro v q t eq
    have e := congrArg x.1 eq
    rw [map_add,map_smul,smul_eq_mul,eval_eq_zero h.kill.dual q,map_zero,add_zero] at e
    have y := (mul_eq_zero.mp e).resolve_right n
    rw [y,zero_smul,zero_add] at eq
    have a : Null A s (0,v) := ⟨fun _ _ _ => rfl,q,eq⟩
    exact ⟨y,congrArg Prod.snd (z a rfl)⟩

end NR15.Tier.Exterior
