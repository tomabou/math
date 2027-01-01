import FastLDMI.Blocking.Attach

/-!
One sparse linear equation is reduced to the two roots. A redundant
equation changes nothing. A fresh equation either determines the value
of a free root or the ratio of two roots. The update witnesses exactly
the new solution space.
-/

namespace FastLDMI.Blocking.Sparse
open LDMI

abbrev Equation (X K : Type) := (X × K) × (X × K)

variable {X K : Type} [Field K]

def eval : Form (Equation X K) X K :=
  fun e z => e.1.2 * z e.1.1 - e.2.2 * z e.2.1

theorem eval_linear : Linear (eval (X := X) (K := K)) where
  add e x y := by simp [eval]; ring
  smul e a x := by simp [eval]; ring

def reduce (N : ℕ) (T : Store X K) (e : Equation X K) :=
  let x := representative N T e.1.1
  let y := representative N T e.2.1
  ((x.1,e.1.2*x.2),(y.1,e.2.2*y.2))

variable [DecidableEq X] [DecidableEq K]

def trial (T : Store X K) (e : Equation X K) : Option (Store X K) :=
  let r := e.1.1
  let s := e.2.1
  let a := e.1.2
  let b := e.2.2
  if r = s then if a = b then none else some (pin T r)
  else if a = 0 then if b = 0 then none else some (pin T s)
  else if b = 0 then some (pin T r)
  else if (T r).1 ≤ (T s).1 then some (attach T r s (b/a))
  else some (attach T s r (a/b))

def offer (N : ℕ) (T : Store X K) (e : Equation X K) := trial T (reduce N T e)

variable {T U : Store X K} {e : Equation X K} {z : X → K} {N : ℕ}

omit [DecidableEq X] [DecidableEq K] in
theorem eval_assign (u : X → K) : eval e (assign N T u) = eval (reduce N T e) u := by
  simp [eval,assign,reduce,mul_assoc]

theorem trial_none (h : trial T e = none) (z : X → K) : eval e z = 0 := by
  rcases e with ⟨⟨r,a⟩,⟨s,b⟩⟩
  simp only [trial] at h
  simp only [eval]
  split_ifs at h <;> simp_all

theorem trial_fresh (h : trial T e = some U) : ∃ w, eval e w ≠ 0 := by
  rcases e with ⟨⟨r,a⟩,⟨s,b⟩⟩
  simp only [trial] at h
  by_cases same : r = s
  · subst s
    refine ⟨basis r,?_⟩
    by_cases eq : a = b
    · simp [eq] at h
    simp [eval,basis,sub_ne_zero,eq]
  by_cases left : a = 0
  · by_cases right : b = 0
    · simp [same,left,right] at h
    exact ⟨basis s,by simp [eval,basis,left,right]⟩
  exact ⟨basis r,by simp [eval,basis,left,(Ne.symm same)]⟩

structure Reduced (T : Store X K) (e : Equation X K) : Prop where
  left : Head T e.1.1
  right : Head T e.2.1
  first : e.1.2 ≠ 0 → (T e.1.1).2.1 = false
  second : e.2.2 ≠ 0 → (T e.2.1).2.1 = false

omit [DecidableEq X] [DecidableEq K] in
theorem reduced [Fintype X] (h : Fit T) (size : Fintype.card X ≤ N) (e : Equation X K) :
    Reduced T (reduce N T e) := by
  obtain ⟨a,_,b⟩ := h.resolve size e.1.1
  obtain ⟨c,_,d⟩ := h.resolve size e.2.1
  exact ⟨a,c,fun u => b (right_ne_zero_of_mul u),fun u => d (right_ne_zero_of_mul u)⟩

omit [DecidableEq X] [DecidableEq K] in
theorem eval_reduce [Fintype X] (h : Fit T) (size : Fintype.card X ≤ N) (e : Equation X K)
    (hz : Legal T z) : eval (reduce N T e) z = eval e z := by
  have a := (h.resolve size e.1.1).2.1 z hz
  have b := (h.resolve size e.2.1).2.1 z hz
  simp only [eval,reduce,mul_assoc]
  rw [← a,← b]

omit [DecidableEq K] in
private theorem solve_left {a b x y : K} (ha : a ≠ 0) :
    x = b/a * y ↔ a*x - b*y = 0 := by
  rw [sub_eq_zero,← mul_right_inj' ha,← mul_assoc,mul_div_cancel₀ _ ha]

theorem trial_some (h : Fit T) (r : Reduced T e) (g : trial T e = some U) :
    Fit U ∧ (∀ z, Legal U z ↔ Legal T z ∧ eval e z = 0) := by
  rcases e with ⟨⟨x,a⟩,⟨y,b⟩⟩
  obtain ⟨hx,hy,fx,fy⟩ := r
  simp only [trial] at g
  simp only [eval] at *
  by_cases same : x = y
  · subst y
    by_cases eq : a = b
    · simp [eq] at g
    simp [eq] at g
    subst U
    refine ⟨pin_fit h hx,fun z => ?_⟩
    rw [pin_legal hx,← sub_mul,mul_eq_zero,or_iff_right (sub_ne_zero.mpr eq)]
  rw [if_neg same] at g
  by_cases left : a = 0
  · by_cases right : b = 0
    · simp [left,right] at g
    simp [left,right] at g
    subst U
    exact ⟨pin_fit h hy,fun z => by simp [pin_legal hy,left,right]⟩
  rw [if_neg left] at g
  by_cases right : b = 0
  · simp [right] at g
    subst U
    exact ⟨pin_fit h hx,fun z => by simp [pin_legal hx,left,right]⟩
  rw [if_neg right] at g
  split at g
  · rename_i le
    cases g
    exact ⟨attach_fit h hx hy same (div_ne_zero right left) le,
      fun z => by rw [attach_legal hx hy same (fx left) (fy right),solve_left left]⟩
  · rename_i lt
    cases g
    refine ⟨attach_fit h hy hx (Ne.symm same) (div_ne_zero left right) (by omega),fun z => ?_⟩
    rw [attach_legal hy hx (Ne.symm same) (fy right) (fx left),solve_left right,
      sub_eq_zero,sub_eq_zero]
    exact and_congr_right fun _ => eq_comm

variable [Fintype X]

theorem offer_none (h : Fit T) (size : Fintype.card X ≤ N) (g : offer N T e = none)
    (hz : Legal T z) : eval e z = 0 := (eval_reduce h size e hz).symm.trans (trial_none g _)

theorem offer_some (h : Fit T) (size : Fintype.card X ≤ N) (g : offer N T e = some U) :
    Fit U ∧ (∀ z, Legal U z ↔ Legal T z ∧ eval e z = 0) ∧ ∃ z, Legal T z ∧ eval e z ≠ 0 := by
  obtain ⟨fit,legal⟩ := trial_some h (reduced h size e) g
  refine ⟨fit,fun z => (legal z).trans (and_congr_right fun hz => ?_),?_⟩
  · rw [eval_reduce h size e hz]
  obtain ⟨w,hw⟩ := trial_fresh g
  exact ⟨assign N T w,h.legal_assign size w,by rw [eval_assign]; exact hw⟩

end FastLDMI.Blocking.Sparse
