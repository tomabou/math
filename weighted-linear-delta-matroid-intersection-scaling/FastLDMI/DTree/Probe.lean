import FastLDMI.DTree.Alternating

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Two external rows testing a single resulting line

The skew entry in the external block records the coefficient of the
empty output. Keeping it in the same formula allows passive children
to be replaced after the provisional choice has already succeeded.
-/

def bar (c : K) : Matrix Bool Bool K :=
  Matrix.of fun i j => if i then if j then 0 else -c else if j then c else 0

def look (h : V) (f r : V → K) : Matrix Bool V K := Matrix.of (Star.target f (away h r))

theorem bar_alt (c : K) : Alt (bar c) := by
  constructor
  · rintro (_|_) <;> rfl
  rintro (_|_) (_|_) <;> simp [bar]

theorem bar_mul (c : K) (t : Bool → K) :
    bar c *ᵥ t = (fun i : Bool => if i then -(c * t false) else c * t true) := by
  ext i
  cases i <;> simp [bar,mulVec,dotProduct]

omit [Fintype V] in
theorem look_mul (h : V) (f r : V → K) (t : Bool → K) :
    (look h f r)ᵀ *ᵥ t = t false • f + t true • away h r := by
  ext i
  simp [look,Star.target,mulVec,dotProduct,mul_comm,add_comm]

theorem see (h : V) (f r z : V → K) (c : K) :
    let t := (fun i : Bool => if i then 0 else -c)
    (bar (r h)) *ᵥ t + look h f r *ᵥ z =
      (fun i : Bool => if i then r h * c + away h r ⬝ᵥ z else f ⬝ᵥ z) := by
  intro t
  rw [bar_mul]
  ext i
  cases i <;> simp [look,Star.target,mulVec,t]

def reply (h : V) (z : V → K) (c : K) : V → K := fun i => if i = h then c else z i

theorem reply_test (h : V) (r z : V → K) (c : K) :
    r ⬝ᵥ reply h z c = r h * c + away h r ⬝ᵥ z := by
  have e : reply h z c = expand h z c 1 := by
    ext j
    by_cases u : j = h
    · subst j; simp [reply]
    rw [expand_away _ _ _ u,one_mul,reply,if_neg u]
  have y : r ⬝ᵥ away h z = away h r ⬝ᵥ z := by
    refine sum_congr rfl fun j _ => ?_
    by_cases n : j = h <;> simp [away,n]
  rw [e,expand,one_smul,dotProduct_add,dotProduct_smul,Star.dot_unit,smul_eq_mul,y,mul_comm c]

theorem probe_result {c : K} {x : H V → K} (n : f h = 1)
    (e : mom x = c • f) :
    X h (Polar.basis (fan h f) *ᵥ x) = reply h (pos x) c := by
  ext i
  by_cases u : i = h
  · subst i
    rw [X_here,basis_mv]
    change (((fan h f)⁻¹)ᵀ *ᵥ mom x) h = _
    rw [e,fan_mom n]
    simp [Star.unitVec,reply]
  rw [X_away _ _ _ u,basis_mv]
  change (fan h f *ᵥ pos x) i = _
  rw [fan_mv,if_neg u,reply,if_neg u]

variable {Q : Rep V K}

theorem Clear.tests (n : f h = 1) (s : Clear (bar (r h)) (look h f r) B Q) :
    Tests (fuse h f B * Q) h r := by
  rintro _ ⟨x,rfl⟩
  rw [fuse,Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,fan_Y n]
  rintro ⟨u,c,m⟩
  rw [probe_result n m,reply_test]
  intro k
  let z := pos (Q *ᵥ x)
  let t := (fun i : Bool => if i then 0 else -c)
  have e : flow (look h f r) B t z = Q *ᵥ x := by
    refine pos_mom rfl ?_
    change -((look h f r)ᵀ *ᵥ t) - B *ᵥ z = _
    rw [look_mul]
    simp only [t,if_true,Bool.false_eq_true,if_false,zero_smul,add_zero,neg_smul,neg_neg]
    rw [slide_mv] at m
    change B *ᵥ z + mom (Q *ᵥ x) = c • f at m
    rw [← m,add_sub_cancel_left]
  have y : bar (r h) *ᵥ t + look h f r *ᵥ z = 0 := by
    rw [see]
    rw [slide_mv] at u k
    change f ⬝ᵥ z = 0 at u
    change r h * c + away h r ⬝ᵥ z = 0 at k
    simp [u,k]
    rfl
  obtain ⟨a,b⟩ := s _ _ y (e.symm ▸ (show On Q (Q *ᵥ x) from ⟨_,rfl⟩))
  have j : Q *ᵥ x = 0 := by
    rw [← e,a,b,flow,mulVec_zero,mulVec_zero,neg_zero,sub_zero]
    funext i; cases i <;> rfl
  rw [j,mulVec_zero,mulVec_zero]

end
end FastLDMI.DTree
