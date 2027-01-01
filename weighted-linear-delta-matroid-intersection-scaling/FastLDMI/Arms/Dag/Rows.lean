import FastLDMI.Arms.Duet

/-! # Two-source upper-triangular column tables

The first two entries of a column are the fixed source and second probe.
Other entries are indexed by the possible intermediate positions.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag

@[ext] structure Col (I K : Type) where
  f : K
  e : K
  r : I → K

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v : Col I K} {s t : Finset I} {i j : I}

namespace Col

instance : Zero (Col I K) := ⟨⟨0,0,0⟩⟩

def eval (u x : Col I K) := u.f * x.f + u.e * x.e + u.r ⬝ᵥ x.r

def on (s : Finset I) (u : Col I K) := Supp s u.r

def plus (u : Col I K) (i : I) (a : K) : Col I K :=
  ⟨u.f,u.e,u.r + a • Star.unitVec K i⟩

def blend (x y : Col I K) (a b : K) : Col I K :=
  ⟨a*x.f+b*y.f,a*x.e+b*y.e,a • x.r + b • y.r⟩

def exit (x y : Col I K) (i : I) : Col I K := y.blend x (x.r i) (- y.r i)

section
omit [LinearOrder I]

@[simp] theorem zero_eval (x : Col I K) : (0 : Col I K).eval x = 0 := by
  change (0 : K) * _ + 0 * _ + (0 : I → K) ⬝ᵥ _ = _
  simp

@[simp] theorem eval_zero (u : Col I K) : u.eval 0 = 0 := by
  change _ * (0 : K) + _ * 0 + _ ⬝ᵥ (0 : I → K) = _
  simp

theorem eval_blend (u x y : Col I K) (a b : K) :
    u.eval (x.blend y a b) = a * u.eval x + b * u.eval y := by
  simp only [eval,blend,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem eval_exit (u x y : Col I K) (i : I) :
    u.eval (x.exit y i) = x.r i * u.eval y - y.r i * u.eval x := by
  rw [exit,eval_blend,neg_mul,sub_eq_add_neg]

omit [Fintype I] in
theorem exit_zero (x y : Col I K) (i : I) : (x.exit y i).r i = 0 := by
  simp [exit,blend,mul_comm]

omit [Fintype I] in
theorem on.mono (n : x.on s) (m : s ⊆ t) : x.on t := Supp.mono n m

omit [Fintype I] in
theorem zero_on (s : Finset I) : (0 : Col I K).on s := fun _ _ => rfl

end

theorem plus_eval (u : Col I K) (i : I) (a : K) (x : Col I K) :
    (u.plus i a).eval x = u.eval x + a * x.r i := by
  simp only [plus,eval,eval,add_dotProduct,smul_dotProduct,dotProduct_comm (Star.unitVec K i),
    Star.dot_unit,smul_eq_mul,add_assoc]

omit [Fintype I] in
theorem on.plus (n : u.on s) (i : I) (a : K) : (u.plus i a).on (insert i s) := by
  intro j e
  simp only [mem_insert,not_or] at e
  simp [Col.plus,e.1,n j e.2]

omit [Fintype I] in
theorem plus_apply (u : Col I K) (i : I) (a : K) : (u.plus i a).r i = u.r i + a := by
  simp [plus]

omit [Fintype I] in
@[simp] theorem plus_zero (u : Col I K) (i : I) : u.plus i 0 = u := by
  simp [plus]

omit [Fintype I] in
theorem plus_ne (n : u.on s) (m : i ∉ s) {a : K} (z : u.plus i a = 0) :
    u = 0 ∧ a = 0 := by
  have l := plus_apply u i a
  rw [z,n i m,zero_add] at l
  have eq : a = 0 := l.symm
  rw [eq,plus_zero] at z
  exact ⟨z,eq⟩

omit [Fintype I] in
theorem on.cut (n : u.on (insert i s)) : ∃ v : Col I K, v.on s ∧ u = v.plus i (u.r i) := by
  refine ⟨u.plus i (-u.r i),fun j m => ?_,?_⟩
  · by_cases k : j = i
    · subst j; simp [Col.plus]
    simp [Col.plus,n j (by simp [k,m]),k]
  ext <;> simp [Col.plus]

end Col

def Ordered (M : I → Col I K) := ∀ i j, i ≤ j → (M i).r j = 0

def Through (M : I → Col I K) (s : Finset I) (u : Col I K) :=
  u.on s ∧ ∀ i ∈ s, u.eval (M i) = 0

def Two (M : I → Col I K) (s : Finset I) (x y : Col I K) :=
  ∀ u, Through M s u → u.eval x = 0 → u.eval y = 0 → u = 0

def Top (s : Finset I) (i : I) := ∀ j ∈ s, j < i

end FastLDMI.Arms.Dag
