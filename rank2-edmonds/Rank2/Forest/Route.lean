import Rank2.Forest.Guards

/-! Paths in the predicate compiler. A numerator and denominator
are lists of sparse factors, one per traversed edge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J T K : Type} [Field K] {B : Support m}
    {P : Palette m J T K} {D : Tree B} {i j : Fin m} {c d : J}

@[simp] theorem score_cons {α : Type} (x : α → K) (a : Sum α) (l : List (Sum α)) :
    score x (a::l) = a.value x * score x l := by simp [score]

@[simp] theorem score_append {α : Type} (x : α → K) (l r : List (Sum α)) :
    score x (l++r) = score x l * score x r := by simp [score]

@[simp] theorem size_cons {α : Type} (a : Sum α) (l : List (Sum α)) :
    size (a::l) = a.weight+1+size l := by simp [size]

@[simp] theorem size_append {α : Type} (l r : List (Sum α)) :
    size (l++r) = size l + size r := by simp [size]

def route (D : Tree B) (c : J) (down : Bool) : ℕ → Fin m → List (Sum (Key m J T))
  | 0, _ => []
  | n+1,i => (if down then -edge c (D.parent i) i else edge c i (D.parent i)) ::
      route D c down n (D.parent i)

def num (D : Tree B) (c : J) (i : Fin m) : List (Sum (Key m J T)) :=
  route D c true (D.depth i) i

def den (D : Tree B) (c : J) (i : Fin m) : List (Sum (Key m J T)) :=
  route D c false (D.depth i) i

theorem route_size (D : Tree B) (c : J) (down : Bool) (n : ℕ) (i : Fin m) :
    size (route (T := T) D c down n i) ≤ 109*n := by
  induction n generalizing i with
  | zero => simp [route,size]
  | succ n ih =>
    rw [route,size_cons]
    have he : (if down then -edge (T := T) c (D.parent i) i
        else edge (T := T) c i (D.parent i)).weight ≤ 108 := by
      split
      · rw [Sum.weight_neg]
        exact edge_weight
      · exact edge_weight
    have := ih (D.parent i)
    omega

theorem den_not_zero (ho : D.Oriented P.C (probe P c)) (hi : B i = true) :
    score P.read (den D c i) ≠ 0 := by
  refine D.descend (P := fun i => score P.read (den D c i) ≠ 0) ?_ ?_ i hi
  · simp [den,D.base,route,score]
  · intro j hj hn ih
    rw [den,D.up _ hj hn,route,score_cons]
    exact mul_ne_zero (by simpa only [Bool.false_eq_true,↓reduceIte,edge_value] using
      (show orient P.C (probe P c) j (D.parent j) ≠ 0 from (ho j hj hn).2)) ih

theorem num_eq (ho : D.Oriented P.C (probe P c)) (hi : B i = true) :
    score P.read (num D c i) =
      D.weight P.C (probe P c) i * score P.read (den D c i) := by
  refine D.descend (P := fun i => score P.read (num D c i) =
      D.weight P.C (probe P c) i * score P.read (den D c i)) ?_ ?_ i hi
  · simp [num,den,D.base,route]
  · intro j hj hn ih
    rw [num,den,D.up _ hj hn,route,route,score_cons,score_cons,D.weight_step _ _ hj hn]
    simp only [Bool.false_eq_true,↓reduceIte,Sum.value_neg,edge_value]
    unfold num den at ih
    rw [ih,Tree.ratio]
    have he := (ho j hj hn).2
    field_simp

def bad (D : Tree B) (c d : J) (i j : Fin m) (u : Tag) : Test (Key m J T) :=
  let a := cross (terminal i c) (Tag.west d i j u)
  let b := cross (terminal j c) (Tag.east d i j u)
  ⟨a :: (num D c i ++ den D c j), b :: (num D c j ++ den D c i),false⟩

theorem bad_size (c d : J) (u : Tag) (hi : B i = true) (hj : B j = true) :
    (bad (T := T) D c d i j u).weight ≤ 24000 * count B := by
  simp only [bad,Test.weight,size_cons,size_append,num,den]
  have ha := (terminal_budget (T := T) i c).cross (Tag.west_budget d i j u)
  have hb := (terminal_budget (T := T) j c).cross (Tag.east_budget d i j u)
  have hi' := D.depth_lt hi
  have hj' := D.depth_lt hj
  have h₁ := route_size (T := T) D c true (D.depth i) i
  have h₂ := route_size (T := T) D c false (D.depth i) i
  have h₃ := route_size (T := T) D c true (D.depth j) j
  have h₄ := route_size (T := T) D c false (D.depth j) j
  omega

theorem bad_value (d : J) (u : Tag) (ho : D.Oriented P.C (probe P c))
    (hi : B i = true) (hj : B j = true) :
    (bad D c d i j u).value P.read =
      Tag.coeff (D.predicted P.C (probe P c)) P.C (probe P d) i j u *
      score P.read (den D c i) * score P.read (den D c j) := by
  rw [Tag.decompose,D.predicted_row _ _ hi,D.predicted_row _ _ hj]
  simp only [bad,Test.value,score_cons,score_append,num_eq ho hi,num_eq ho hj,
    cross_value,col_terminal,wedge,sign,Bool.false_eq_true,↓reduceIte,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  ring

theorem bad_iff (d : J) (u : Tag) (ho : D.Oriented P.C (probe P c))
    (hi : B i = true) (hj : B j = true) :
    (bad D c d i j u).value P.read ≠ 0 ↔
      Tag.coeff (D.predicted P.C (probe P c)) P.C (probe P d) i j u ≠ 0 := by
  rw [bad_value d u ho hi hj]
  simp [den_not_zero ho hi,den_not_zero ho hj]

theorem certifies (ho : D.Oriented P.C (probe P c))
    (hi : B i = true) (hj : B j = true) {u : Tag}
    (h : (bad D c d i j u).value P.read ≠ 0) :
    ¬Local (D.predicted P.C (probe P c)) P.C (probe P d) B :=
  Tag.small _ _ _ _ _ _ _ hi hj ((bad_iff d u ho hi hj).mp h)

theorem witnessed (ho : D.Oriented P.C (probe P c))
    (h : ¬Local (D.predicted P.C (probe P c)) P.C (probe P d) B) :
    ∃ i j, B i = true ∧ B j = true ∧ ∃ u, (bad D c d i j u).value P.read ≠ 0 := by
  obtain ⟨i,j,hi,hj,u,he⟩ := Tag.fail h
  exact ⟨i,j,hi,hj,u,(bad_iff d u ho hi hj).mpr he⟩

end Rank2.Forest.Circuit
