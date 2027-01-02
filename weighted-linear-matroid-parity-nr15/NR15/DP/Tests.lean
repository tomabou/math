import NR53.Skew

/-! Success in a directed acyclic comparison. Columns indexed by V are
transit columns. The two probes are arbitrary numerical columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset Matrix
variable {F : Type} [Field F]

abbrev Col (F : Type) := ℕ → F
abbrev Columns (F : Type) := ℕ → Col F

def read (P : Finset ℕ) (x a : Col F) : F := ∑ i ∈ P, x i * a i

def Vanish (P : Finset ℕ) (x : Col F) : Prop := ∀ i ∈ P, x i = 0

variable {P Q D R V : Finset ℕ} {A : Columns F} {x y a b c : Col F} {i : ℕ}

theorem read_congr (hy : ∀ i ∈ P, x i = y i) (hc : ∀ i ∈ P, a i = c i) :
    read P x a = read P y c :=
  sum_congr rfl fun i hi => by rw [hy i hi,hc i hi]

theorem Vanish.left (h : Vanish P x) (a : Col F) : read P x a = 0 :=
  sum_eq_zero fun i hi => by rw [h i hi,zero_mul]

theorem Vanish.right (h : Vanish P a) (x : Col F) : read P x a = 0 :=
  sum_eq_zero fun i hi => by rw [h i hi,mul_zero]

theorem read_split (P D : Finset ℕ) (x a : Col F) :
    read P x a = read (P \ D) x a + read (P ∩ D) x a := by
  unfold read
  rw [← sum_union (disjoint_sdiff_inter P D),sdiff_union_inter]

theorem read_sub (P : Finset ℕ) (x a b : Col F) (t : F) :
    read P x (a - t • b) = read P x a - t * read P x b := by
  simp only [read,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
    mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun i hi => mul_left_comm _ _ _)

structure Pair (V : Finset ℕ) (A : Columns F) (a b : Col F) (P : Finset ℕ) : Prop where
  two : (P \ V).card = 2
  inject : ∀ x : Col F, (∀ j ∈ P ∩ V, read P x (A j) = 0) →
    read P x a = 0 → read P x b = 0 → Vanish P x

theorem Pair.swap (h : Pair V A a b P) : Pair V A b a P :=
  ⟨h.two, fun x z u v => h.inject x z v u⟩

theorem pair_sub (t : F) : Pair V A a (b - t • a) P ↔ Pair V A a b P := by
  constructor
  · intro h
    refine ⟨h.two,fun x q u w => h.inject _ q u ?_⟩
    rw [read_sub,u,w,mul_zero,sub_zero]
  · intro h
    refine ⟨h.two,fun x q u w => h.inject _ q u ?_⟩
    rwa [read_sub,u,mul_zero,sub_zero] at w

theorem of_square {I J : Type} [Fintype I] [Fintype J] (B : Matrix I J F)
    (h : Fintype.card I = Fintype.card J)
    (inj : ∀ x, B *ᵥ x = 0 → x = 0) : Function.Surjective B.mulVec := by
  let e : J ≃ I := Fintype.equivOfCardEq h.symm
  have reg : NR53.Skew.Regular (B.submatrix e id) := by
    intro x z
    apply inj
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun z j
  intro y
  obtain ⟨x,hx⟩ := reg.surj (y ∘ e)
  refine ⟨x,?_⟩
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun hx j

def extend (P : Finset ℕ) (x : ↥P → F) (i : ℕ) := if h : i ∈ P then x ⟨i,h⟩ else 0

theorem extend_in (x : ↥P → F) (i : ↥P) : extend P x i.val = x i :=
  dite_eq_left i.property

theorem read_extend (P : Finset ℕ) (x : ↥P → F) (a : Col F) :
    read P (extend P x) a = ∑ i : ↥P, a i.val * x i := by
  unfold read
  rw [← sum_attach]
  exact sum_congr rfl fun i hi => by rw [extend_in,mul_comm]

def grid (P V : Finset ℕ) (A : Columns F) (a b : Col F) :
    Matrix (↥(P ∩ V : Finset ℕ) ⊕ Bool) ↥P F :=
  Matrix.of fun r i => (Sum.elim (fun j => A j.val) (fun t => if t then a else b) r) i.val

theorem Pair.interpolate (h : Pair V A a b P) (f : Col F) (s t : F) :
    ∃ x : Col F, (∀ j ∈ P ∩ V, read P x (A j) = f j) ∧
      read P x a = s ∧ read P x b = t := by
  have card : Fintype.card (↥(P ∩ V : Finset ℕ) ⊕ Bool) = Fintype.card ↥P := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool,Fintype.card_coe,
      ← h.two,card_inter_add_card_sdiff]
  have inj : ∀ x, grid P V A a b *ᵥ x = 0 → x = 0 := by
    intro x hx
    have u : Vanish P (extend P x) := by
      apply h.inject
      · intro j hj
        rw [read_extend]
        exact congrFun hx (Sum.inl ⟨j,hj⟩)
      · rw [read_extend]
        exact congrFun hx (Sum.inr true)
      · rw [read_extend]
        exact congrFun hx (Sum.inr false)
    ext i
    rw [← extend_in x i]
    exact u i.val i.property
  obtain ⟨x,hx⟩ := of_square _ card inj
    (Sum.elim (fun j => f j.val) (fun d => if d then s else t))
  refine ⟨extend P x,?_,?_,?_⟩
  · intro j hj
    rw [read_extend]
    exact congrFun hx (Sum.inl ⟨j,hj⟩)
  · rw [read_extend]
    exact congrFun hx (Sum.inr true)
  · rw [read_extend]
    exact congrFun hx (Sum.inr false)

theorem Pair.nonzero (h : Pair V A a b P) : ¬ Vanish P a := by
  intro v
  obtain ⟨x,_,hx,_⟩ := h.interpolate 0 1 0
  exact zero_ne_one ((v.right _).symm.trans hx)

end NR15.DP
