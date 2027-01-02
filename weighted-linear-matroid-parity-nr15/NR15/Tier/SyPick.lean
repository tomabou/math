import NR15.Tier.SyMark
import NR53.Argmax
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F]

def best (n : ℕ) (f : ℕ → F) := largest (fun i => decide (f i ≠ 0)) (fun _ => 0) n
def check (n : ℕ) (f : ℕ → F) :=
  decide (best n f < n ∧ f (best n f) ≠ 0)

theorem checks {f : ℕ → F} : check n f = true ↔ ∃ i < n, f i ≠ 0 := by
  rw [check,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨i,d,w⟩
  have m := (largest_spec (fun i => decide (f i ≠ 0)) (fun _ => 0) n _ d (decide_eq_true w)).1
  refine ⟨?_,of_decide_eq_true m⟩
  unfold best
  exact (largest_bound _ _ _).elim id fun q => q.trans_lt (by omega)

def key (A : ArrayIn F) (s : State F) (i : ℕ) :=
  value (A.2 i) (left s) (time s)
def tailValue (A : ArrayIn F) (s : State F) (i : ℕ) :=
  value (A.2 i) (right s) (time s)

def slope (A : ArrayIn F) (s : State F) (i : ℕ) := tailValue A s i / key A s i
def remnant (A : ArrayIn F) (s : State F) (x : F) (i : ℕ) :=
  tailValue A s i - x*key A s i

def chooseAt (A : ArrayIn F) (s : State F) (i : ℕ) : Mode F :=
  let f := slope A s i
  if i < A.1 ∧ key A s i ≠ 0 then
    if check A.1 (remnant A s f) then (3,0) else (2,f)
  else if check A.1 (tailValue A s) then (1,0) else (0,0)
def mode (A : ArrayIn F) (s : State F) :=
  chooseAt A s (best A.1 (key A s))

theorem Room.test (a : Room A s) (m : i < A.1) (d : key A s i ≠ 0) (t : j < A.1) :
    remnant A s (slope A s i) j = 0 := by
  obtain ⟨x,y,b,h⟩ := a
  have z (k) (u : k < A.1) : x*key A s k + y*tailValue A s k = 0 := h _ u
  have r : y ≠ 0 := by
    intro l
    have v := z _ m
    rw [l,zero_mul,add_zero] at v
    exact (mul_ne_zero (b.resolve_right (not_ne_iff.mpr l)) d) v
  rw [remnant,slope,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff d]
  apply mul_left_cancel₀ r
  linear_combination key A s i * z _ t - key A s j * z _ m

theorem choose (A : ArrayIn F) (s : State F) : Pick A s (mode A s) := by
  unfold mode chooseAt
  dsimp only
  split
  next w =>
    split
    next h =>
      obtain ⟨j,t,l⟩ := checks.mp h
      exact .enter (fun q => l (q.test w.1 w.2 t))
    next h =>
      rw [checks] at h
      push Not at h
      refine .grow _ ⟨_,w.1,w.2⟩ ?_
      intro j t
      rw [one_mul,neg_mul,add_comm,← sub_eq_add_neg]
      exact h j t
  next w =>
    have q : ¬Hit A (time s) (left s) := fun y =>
      w (of_decide_eq_true (show check A.1 (key A s) = true from checks.mpr y))
    split
    next h => exact .fall q (checks.mp h)
    next h => exact .sleep q (fun y => h (checks.mpr y))

end NR15.Solo
