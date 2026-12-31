import Rank2.Forest.Separate
import Rank2.Forest.Atlas

/-! Screening of candidates and the two nonzero pivot positions.
After a successful line test, one determinant at each vertex detects
all self-obstructions, independent of the number of right-hand sides. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {K J H : Type} [Field K] {m : ℕ}
    {C : Mid m K} {R : Matrix (Line m) J K} {b : Right m K} {i : Fin m}
    {D B : Support m} {T : Tree B}

def pivotIndex (b : Right m K) (i : Fin m) : Fin 2 := by
  classical
  exact if b (i,0) () = 0 then 1 else 0

def opposite (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

theorem pivot_ne (h : col b i ≠ 0) : b (i,pivotIndex b i) () ≠ 0 := by
  classical
  unfold pivotIndex
  split
  · rename_i hz
    intro he
    apply h
    ext j ⟨⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hz
    · exact he
  · assumption

theorem perp_pivot_ne (h : col b i ≠ 0) :
    perp (col b i) () (opposite (pivotIndex b i)) ≠ 0 := by
  have hp := pivot_ne h
  rcases (show pivotIndex b i = 0 ∨ pivotIndex b i = 1 by omega) with e|e
  · rw [e] at hp ⊢
    exact hp
  · rw [e] at hp ⊢
    exact neg_ne_zero.mpr hp

def Tree.inputPos (T : Tree B) (b : Right m K) : Line m :=
  (T.root,pivotIndex b T.root)

def Tree.outputPos (T : Tree B) (b : Right m K) : Line m :=
  (T.root,opposite (pivotIndex b T.root))

theorem Tree.output_ne (T : Tree B) (C : Mid m K) (hl : Live B b) :
    T.predicted C b () (T.outputPos b) ≠ 0 := by
  change row (T.predicted C b) T.root () (opposite (pivotIndex b T.root)) ≠ 0
  rw [T.predicted_row _ _ T.mem,T.weight_root,one_smul]
  exact perp_pivot_ne (hl _ T.mem)

def Screen (B : Support m) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) :=
  OnLine B b (actual R) ∧ ∀ i, B i = true → orient C b i i = 0

theorem Screen.no_self (h : Screen B C b R) (hi : B i = true) :
    ¬Witness C (actual R) i i := by
  rintro ⟨c,d,he⟩
  obtain ⟨x,hx⟩ := h.1 c
  obtain ⟨y,hy⟩ := h.1 d
  apply he
  rw [hx i hi,hy i hi,Matrix.mul_smul,smul_wedge,wedge_smul,← orient,h.2 i hi,
    mul_zero,mul_zero]

variable [Fintype J] {v : Matrix J Unit K}

theorem screening_failure (T : Tree B) (hl : Live B (R*v))
    (h : ¬ Screen B C (R*v) R) : Obstruction D B T C (R*v) R := by
  by_cases hr : RankTwo B (actual R)
  · exact .two hr
  have hon := (line_iff (q := T.inputPos (R*v)) (v := v) T.mem
    (pivot_ne (hl _ T.mem))).mpr hr
  have hd : ¬ ∀ i, B i = true → orient C (R*v) i i = 0 := fun e => h ⟨hon,e⟩
  push Not at hd
  obtain ⟨i,hi,he⟩ := hd
  exact .self hi (orient_witness he)

structure Partition (D : Support m) (A : H → Support m) : Prop where
  cover : ∀ i, D i = true → ∃ t, A t i = true
  inside : ∀ t, Inside (A t) D
  apart : ∀ t t', t ≠ t' → Apart (A t) (A t')

/-- A general way to assemble a state. A previously excluded component
is allowed to skip screening as long as it retains an obstruction. -/
def assemble (D : Support m) (A : H → Support m) (T : ∀ t, Tree (A t))
    (b : Right m K) (selected : H → Bool) : Atlas m H where
  active := D
  passive := fun i => !D i
  blocked := fun _ => false
  set := A
  tree := T
  selected := selected
  outPivot := fun p => (T p).outputPos b
  inPivot := fun p => (T p).inputPos b

omit [Fintype J] in
theorem assemble_valid {A : H → Support m} {T : ∀ t, Tree (A t)} {sel : H → Bool}
    (ha : Partition D A) (hl : Live D b) (hr : ∀ i, D i = false → ∀ j c, R (i,j) c = 0)
    (ho : ∀ t, (T t).Oriented C b)
    (hs : ∀ t, sel t = true → Screen (A t) C b R)
    (hc : ∀ t, sel t = false → Obstruction D (A t) (T t) C b R) :
    (assemble D A T b sel).Valid C b R := by
  refine ⟨hl,hr,?_,?_,?_,?_,ha.cover,ha.inside,ha.apart,ho,?_,?_,?_,hc⟩
  · exact fun i h => by simpa [assemble] using h
  · intro i h; contradiction
  · exact fun _ _ => rfl
  · exact fun i h => Or.inl (by simpa [assemble] using h)
  · exact fun t => ⟨(T t).mem,(T t).output_ne _ (fun i hi => hl i (ha.inside t i hi))⟩
  · exact fun t => ⟨(T t).mem,pivot_ne (hl _ (ha.inside t _ (T t).mem))⟩
  · exact fun t => (hs t t.property).1

end Rank2.Forest
