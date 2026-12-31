import Rank2.Reduce.Layout

/-! The selector of a padded restriction has a zero column for
each unused scalar position. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}

def slice (s : Layout m q) (v : T → K) (r : Line q) : K :=
  match s.slot r.1 with
  | none => 0
  | some i => v (i,r.2)

def E (s : Layout m q) (K : Type) [Field K] : Matrix T (Line q) K :=
  Matrix.of fun i j => if s.slot j.1 = some i.1 ∧ j.2 = i.2 then 1 else 0

def core (s : Layout m q) (B : Mid m K) := (s.E K)ᵀ * B * s.E K
def right (s : Layout m q) (D : Matrix T J K) := (s.E K)ᵀ * D
def lift (s : Layout m q) (z : Fin q → K) (i : Fin m) :=
  ∑ l, if s.slot l = some i then z l else 0

theorem out (s : Layout m q) (z : Fin q → K) : Within s.area (s.lift z) := by
  intro i hi
  by_contra h
  apply hi
  exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (mem.mpr ⟨j,e⟩)

theorem at_eq (hl : s.slot l = some i) (z : Fin q → K) : s.lift z i = z l := by
  rw [lift,Finset.sum_eq_single l,ite_eq_left hl]
  · exact fun j _ hn => ite_eq_right fun e => hn (s.unique e hl)
  · simp

theorem onto (s : Layout m q) (h : Within s.area x) : ∃ z, s.lift z = x := by
  refine ⟨fun j => (s.slot j).elim 0 x, ?_⟩
  funext i
  by_cases hi : i ∈ s.area
  · obtain ⟨l,hl⟩ := mem.mp hi
    rw [at_eq hl,hl]; rfl
  · have h₁ : x i = 0 := not_not.mp (mt (h i) hi)
    rw [h₁]
    exact not_not.mp (mt (s.out _ i) hi)

theorem scale (s : Layout m q) (z : Fin q → K) :
    scales (s.lift z) = s.E K * scales z * (s.E K)ᵀ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [scales,Matrix.diagonal_apply,Prod.mk.injEq,lift,
    Matrix.transpose_apply,Matrix.mul_diagonal,E,Matrix.of_apply,
    Fin.sum_univ_two,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      apply Finset.sum_congr rfl
      intro l _
      fin_cases i <;> by_cases h : s.slot l = some a <;> simp [h]
  · next he =>
      symm
      apply Finset.sum_eq_zero
      intro l _
      split_ifs <;> simp_all

theorem right_eq (hl : s.slot l = some i) (D : Matrix T J K) (j : J) :
    s.right D (l,α) j = D (i,α) j := by
  rw [right,Matrix.mul_apply,Finset.sum_eq_single (i,α)]
  · simp [E,hl]
  · rintro ⟨r,b⟩ _ hn
    simp only [E,Matrix.transpose_apply,Matrix.of_apply,hl,Option.some.injEq]
    rw [ite_eq_right (fun he => hn (Prod.ext he.1 he.2).symm),zero_mul]
  · simp

theorem right_void (hl : s.slot l = none) (D : Matrix T J K) (j : J) :
    s.right D (l,α) j = 0 := by simp [right,Matrix.mul_apply,E,hl]

theorem left_eq (hl : s.slot l = some i) (A : Matrix I T K) (j : I) :
    (A * s.E K) j (l,α) = A j (i,α) := by
  change (A * s.E K)ᵀ (l,α) j = _
  rw [Matrix.transpose_mul]
  exact right_eq hl _ _

theorem left_void (hl : s.slot l = none) (A : Matrix I T K) (j : I) :
    (A * s.E K) j (l,α) = 0 := by simp [Matrix.mul_apply,E,hl]

theorem core_eq (hl : s.slot l = some i) (ho : s.slot o = some j) (B : Mid m K) :
    s.core B (l,α) (o,β) = B (i,α) (j,β) := by rw [core,left_eq ho]; exact right_eq hl _ _

theorem slice_eq (s : Layout m q) (v : T → K) :
    replicateRow Unit v * s.E K = replicateRow Unit (s.slice v) := by
  ext u ⟨l,α⟩
  cases hl : s.slot l with
  | none => rw [left_void hl]; simp [slice,hl]
  | some i => rw [left_eq hl]; simp [slice,hl]

theorem E_map (s : Layout m q) (f : K →+* F) : (s.E K).map f = s.E F := by
  ext; simp [E,apply_ite f]

theorem regular_iff (s : Layout m q) (B : Mid m K) (z : Fin q → K) :
    regular B (scales (s.lift z)) ↔ regular (s.core B) (scales z) := by
  rw [scale,Internal.restrict_regular]; rfl

end Layout
end Rank2.Local
