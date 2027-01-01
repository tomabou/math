import WLMI.Spec
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generalized inverses with an ordered column profile

A partial result B has BA upper triangular. Each row of B is zero or
the corresponding column of BA is a unit column. When ABA=A these
conditions give the greedy basis in the prescribed column order.
-/
noncomputable section
namespace WLMI.Gauss
open Finset
abbrev Mat (K : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) K
abbrev Sq (K : Type) (n : ℕ) := Mat K n n

variable {K : Type} [Field K] {m n k : ℕ}

def res (A : Mat K m n) (B : Mat K n m) := A - A * (B*A)

def Upper (Q : Sq K n) := ∀ i j, j < i → Q i j = 0
def UnitAt (Q : Sq K n) (i : Fin n) := ∀ j, Q j i = if j = i then 1 else 0
def RowZero (A : Mat K m n) (i : Fin m) := ∀ k, A i k = 0
def ColZero (A : Mat K m n) (j : Fin n) := ∀ i, A i j = 0

structure Proper (A : Mat K m n) (B : Mat K n m) : Prop where
  upper : Upper (B*A)
  piv : ∀ i, RowZero B i ∨ UnitAt (B*A) i

structure Full (A : Mat K m n) (B : Mat K n m) : Prop extends Proper A B where
  done : res A B = 0

variable {A : Mat K m n} {B E : Mat K n m} {i : Fin n}

theorem RowZero.mul {U : Mat K m n} {j : Fin m} (h : RowZero U j) (V : Mat K n k) :
    RowZero (U*V) j := by
  intro a
  unfold RowZero at h
  simp [Matrix.mul_apply,h]

theorem ColZero.mul {V : Mat K m n} (h : ColZero V i) (U : Mat K k m) :
    ColZero (U*V) i := by
  intro a
  unfold ColZero at h
  simp [Matrix.mul_apply,h]

theorem UnitAt.mul {Q : Sq K n} (h : UnitAt Q i) (M : Mat K k n) (j : Fin k) :
    (M*Q) j i = M j i := by
  unfold UnitAt at h
  simp [Matrix.mul_apply,h,mul_ite]

theorem unit_zero (h : UnitAt (B*A) i) : ColZero (res A B) i := by
  intro j
  simp [res,h.mul]

theorem Upper.mul {P Q : Sq K n} (hp : Upper P) (hq : Upper Q) : Upper (P*Q) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro u _
  rcases lt_or_ge u i with hu|hu
  · exact mul_eq_zero_of_left (hp _ _ hu) _
  · exact mul_eq_zero_of_right _ (hq _ _ (h.trans_le hu))

theorem zero_proper (A : Mat K m n) : Proper A 0 := by
  exact ⟨by simp [Upper],fun _ => .inl fun _ => rfl⟩

def append (A : Mat K m n) (B E : Mat K n m) :=
  B + (1 - B*A) * E * (1 - A*B)

theorem append_mul (A : Mat K m n) (B E : Mat K n m) :
    append A B E * A = B*A + E*res A B - (B*A)*(E*res A B) := by
  have he : (1-A*B)*A = res A B := by rw [Matrix.sub_mul, Matrix.one_mul,Matrix.mul_assoc,res]
  rw [append,Matrix.add_mul,Matrix.mul_assoc _ (1-A*B),he, Matrix.mul_assoc _ E,
    Matrix.sub_mul,Matrix.one_mul,add_sub_assoc]

theorem residual (A : Mat K m n) (B E : Mat K n m) :
    res A (append A B E) = res (res A B) E := by
  unfold res
  rw [append_mul]
  simp only [res,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem Proper.append (h : Proper A B) (hf : Proper (res A B) E) :
    Proper A (append A B E) := by
  constructor
  · intro i j hj
    simp only [append_mul,Matrix.sub_apply,Matrix.add_apply,h.upper i j hj,
      hf.upper i j hj,(h.upper.mul hf.upper) i j hj,add_zero,sub_zero]
  · intro i
    rcases h.piv i with hu|hu
    · rcases hf.piv i with hv|hv
      · left
        have he : RowZero ((1-B*A)*E) i := by
          rw [Matrix.sub_mul,Matrix.one_mul]
          intro j
          rw [Matrix.sub_apply,hv j,((hu.mul A).mul E) j,sub_zero]
        intro j
        rw [Gauss.append,Matrix.add_apply,hu j,(he.mul _) j,add_zero]
      · right
        intro j
        rw [append_mul,Matrix.sub_apply,Matrix.add_apply,hv j,hv.mul]
        abel
    · right
      have he := (unit_zero hu).mul E
      intro j
      rw [append_mul,Matrix.sub_apply,Matrix.add_apply,he j,(he.mul (B*A)) j,
        add_zero,sub_zero,hu j]

end WLMI.Gauss
end

/-! # Applying a generalized inverse in one quadrant -/
noncomputable section
namespace WLMI.Gauss
open Finset
variable {K : Type} [Field K] {m : ℕ}

def atSide (s : Bool) (i : Fin m) : Fin (m+m) :=
  if s then Fin.natAdd m i else Fin.castAdd m i

def offset (s : Bool) (u : Fin (m+m)) : Option (Fin m) :=
  match finSumFinEquiv.symm u with
  | .inl i => if s then none else some i
  | .inr i => if s then some i else none

@[simp] theorem offset_at (s : Bool) (i : Fin m) : offset s (atSide s i) = some i := by
  cases s <;> simp only [offset,atSide, ite_true, Bool.false_eq_true,ite_false,
    finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem offset_other (s : Bool) (i : Fin m) : offset s (atSide (!s) i) = none := by
  cases s <;> simp only [offset,atSide,Bool.not_true,Bool.not_false, ite_true, Bool.false_eq_true,ite_false,
    finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd]

theorem side_inj (s : Bool) : Function.Injective (atSide (m := m) s) := by
  intro i j h
  simpa using congrArg (offset s) h

theorem side_lt {i j : Fin m} (s : Bool) : atSide s i < atSide s j ↔ i < j := by
  cases s <;> simp only [atSide,ite_true,Bool.false_eq_true,ite_false,Fin.lt_def,
    Fin.val_natAdd,Fin.val_castAdd,add_lt_add_iff_left]

theorem side_cases (s : Bool) (i : Fin (m+m)) :
    (∃ u, i = atSide s u) ∨ ∃ u, i = atSide (!s) u := by
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := m) (n := m)).surjective i
  cases s <;> cases z <;> simp [atSide]

def part (s t : Bool) (A : Sq K (m+m)) : Sq K m :=
  A.submatrix (atSide s) (atSide t)

def place (s t : Bool) (E : Sq K m) : Sq K (m+m) :=
  Matrix.of fun i j => ((offset s i).map fun u =>
    ((offset t j).map fun v => E u v).getD 0).getD 0

def Clear (A : Sq K (m+m)) (s t : Bool) : Prop :=
  ∀ u v, A (atSide s u) (atSide t v) = 0

def Ready (A : Sq K (m+m)) (s t : Bool) : Prop :=
  t = true → Clear A s false

variable {s t a b : Bool} {E : Sq K m} {A : Sq K (m+m)}

theorem place_zero (E : Sq K m) (s t : Bool) (i : Fin m) :
    RowZero (place s t E) (atSide (!s) i) := by
  intro j
  simp [place]

theorem place_known (E : Sq K m) (s t : Bool) (i j : Fin m) :
    place s t E (atSide s i) (atSide t j) = E i j := by simp [place]

theorem place_other (E : Sq K m) (s t : Bool) (i : Fin (m+m)) (j : Fin m) :
    place s t E i (atSide (!t) j) = 0 := by simp [place]; cases offset s i <;> rfl

theorem sum_side (s : Bool) (f : Fin (m+m) → K) (hz : ∀ i, f (atSide (!s) i) = 0) :
    ∑ i, f i = ∑ i, f (atSide s i) := by
  symm
  apply sum_of_injOn (atSide s)
  · exact (side_inj s).injOn
  · exact fun _ _ => mem_univ _
  · intro u _ hu
    rcases side_cases s u with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (hu ⟨i,mem_univ _,rfl⟩).elim
    · exact hz i
  · exact fun _ _ => rfl

theorem placed_mul (E : Sq K m) (A : Sq K (m+m)) (s t : Bool) (i : Fin m) (j : Fin (m+m)) :
    (place t s E * A) (atSide t i) j = ∑ u, E i u * A (atSide s u) j := by
  rw [Matrix.mul_apply,sum_side s _ (by intro u; simp [place_other])]
  simp only [place_known]

theorem local_mul (E : Sq K m) (A : Sq K (m+m)) (s t : Bool) (i j : Fin m) :
    (place t s E * A) (atSide t i) (atSide t j) = (E * part s t A) i j := by
  rw [placed_mul,Matrix.mul_apply]; rfl

theorem placed_proper (h : Proper (part s t A) E) (ha : Ready A s t) :
    Proper A (place t s E) := by
  constructor
  · intro i j hji
    rcases side_cases t i with ⟨u,rfl⟩|⟨u,rfl⟩
    · rcases side_cases t j with ⟨v,rfl⟩|⟨v,rfl⟩
      · rw [local_mul]
        exact h.upper u v ((side_lt t).mp hji)
      · cases t
        · simp [atSide,Fin.lt_def] at hji
          omega
        · rw [placed_mul]
          apply sum_eq_zero
          intro v' _
          exact mul_eq_zero_of_right _ (ha rfl v' v)
    · exact ((place_zero E t s u).mul A) _
  · intro i
    rcases side_cases t i with ⟨u,rfl⟩|⟨u,rfl⟩
    · rcases h.piv u with hz|hu
      · left
        intro j
        rcases side_cases s j with ⟨v,rfl⟩|⟨v,rfl⟩
        · exact (place_known E t s u v).trans (hz v)
        · exact place_other _ _ _ _ _
      · right
        intro j
        rcases side_cases t j with ⟨v,rfl⟩|⟨v,rfl⟩
        · simp only [local_mul,hu v,(side_inj t).eq_iff]
        · have hn : atSide (!t) v ≠ atSide t u := by
            intro he; have := congrArg (offset t) he; simp at this
          rw [ite_eq_right hn]
          exact ((place_zero E t s v).mul A) _
    · exact .inl (place_zero _ _ _ _)

theorem local_res (E : Sq K m) (A : Sq K (m+m)) (s t a b : Bool) (i j : Fin m) :
    res A (place t s E) (atSide a i) (atSide b j) =
    A (atSide a i) (atSide b j) - ∑ v, A (atSide a i) (atSide t v) *
      ∑ u, E v u * A (atSide s u) (atSide b j) := by
  rw [res,Matrix.sub_apply,Matrix.mul_apply]
  rw [sum_side t _ (by intro u; rw [((place_zero E t s u).mul A) _,mul_zero])]
  simp only [placed_mul]

theorem cleared (h : Full (part s t A) E) : Clear (res A (place t s E)) s t := by
  intro i j
  rw [local_res]
  have he := congrArg (fun M => M i j) h.done
  exact he

theorem clear_keep (h : Clear A a b) (hp : Clear A a t ∨ Clear A s b) (E : Sq K m) :
    Clear (res A (place t s E)) a b := by
  intro i j
  rw [local_res,h i j]
  rcases hp with hp|hp
  · simp [show ∀ v, A (atSide a i) (atSide t v) = 0 from hp i]
  · simp [show ∀ u, A (atSide s u) (atSide b j) = 0 from fun u => hp u j]

end WLMI.Gauss
end

/-! # Four recursive eliminations of half the size -/
noncomputable section
namespace WLMI.Gauss
variable {K : Type} [Field K] {m : ℕ} {A B : Sq K (m+m)}
  {s t a b : Bool} {f : Sq K m → Sq K m}

def scalar (A : Sq K 1) : Sq K 1 := Matrix.of fun _ _ => (A 0 0)⁻¹

theorem scalar_full (A : Sq K 1) : Full A (scalar A) := by
  constructor
  · constructor
    · intro i j h; omega
    · intro i
      by_cases h₀ : A 0 0 = 0
      · left; intro j; simp [scalar,h₀]
      · right
        intro j
        have hi : i = 0 := Subsingleton.elim _ _
        have hj : j = 0 := Subsingleton.elim _ _
        simp [hi,hj,scalar,Matrix.mul_apply,h₀]
  · ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    by_cases h : A 0 0 = 0 <;> simp [res,scalar,Matrix.mul_apply,hi,hj,h]

def update (f : Sq K m → Sq K m) (s t : Bool) (A B : Sq K (m+m)) : Sq K (m+m) :=
  append A B (place t s (f (part s t (res A B))))

theorem update_proper (hf : ∀ C, Full C (f C)) (h : Proper A B)
    (ha : Ready (res A B) s t) : Proper A (update f s t A B) :=
  h.append (placed_proper (hf _).toProper ha)

theorem update_clear (hf : ∀ C, Full C (f C)) :
    Clear (res A (update f s t A B)) s t := by
  rw [update,residual]
  exact cleared (hf _)

theorem updated (f : Sq K m → Sq K m) (h : Clear (res A B) a b)
    (ha : Clear (res A B) a t ∨ Clear (res A B) s b) :
    Clear (res A (update f s t A B)) a b := by
  rw [update,residual]
  exact clear_keep h ha _

def sweep (f : Sq K m → Sq K m) (A : Sq K (m+m)) : Sq K (m+m) :=
  let B₁ := update f false false A 0
  let B₂ := update f true false A B₁
  let B₃ := update f false true A B₂
  update f true true A B₃

theorem sweep_full (hf : ∀ C, Full C (f C)) (A : Sq K (m+m)) : Full A (sweep f A) := by
  let B₁ := update f false false A 0
  let B₂ := update f true false A B₁
  let B₃ := update f false true A B₂
  have p₁ : Proper A B₁ := update_proper hf (zero_proper _) (by simp [Ready])
  have z₁ : Clear (res A B₁) false false := update_clear hf
  have p₂ : Proper A B₂ := update_proper hf p₁ (by simp [Ready])
  have z₂ : Clear (res A B₂) false false := updated f z₁ (.inl z₁)
  have y₂ : Clear (res A B₂) true false := update_clear hf
  have p₃ : Proper A B₃ := update_proper hf p₂ (fun _ => z₂)
  have z₃ : Clear (res A B₃) false false := updated f z₂ (.inr z₂)
  have y₃ : Clear (res A B₃) true false := updated f y₂ (.inr z₂)
  have x₃ : Clear (res A B₃) false true := update_clear hf
  have z : Clear (res A (sweep f A)) false false := updated f z₃ (.inl x₃)
  have y : Clear (res A (sweep f A)) true false := updated f y₃ (.inr y₃)
  have x : Clear (res A (sweep f A)) false true := updated f x₃ (.inl x₃)
  have t : Clear (res A (sweep f A)) true true := update_clear hf
  refine ⟨update_proper hf p₃ (fun _ => y₃),?_⟩
  ext i j
  rcases side_cases false i with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases side_cases false j with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact z _ _
  · exact x _ _
  · exact y _ _
  · exact t _ _

end WLMI.Gauss
end
