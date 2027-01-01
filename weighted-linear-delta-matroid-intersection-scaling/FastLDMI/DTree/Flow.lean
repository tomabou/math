import FastLDMI.DTree.Bundle

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The exact boundary system for gluing primitive lines -/

def flow (F : Matrix T V K) (B : Matrix V V K) (t : T → K) (z : V → K) : H V → K :=
  Sum.elim z (-(Fᵀ *ᵥ t) - B *ᵥ z)

def Clear (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K) (Q : Rep V K) :=
  ∀ t z, E *ᵥ t + F *ᵥ z = 0 → On Q (flow F B t z) → t = 0 ∧ z = 0

def border (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K) :
    Matrix (T ⊕ V) (T ⊕ V) K :=
  Matrix.fromBlocks E F (-Fᵀ) (-B)

variable {v : Signals g K} {t : T → K} {s : I ⊕ I → K} {x : H V → K}

theorem sum_parts {α β K : Type} {x y : α ⊕ β → K} :
    x = y ↔ x ∘ inl = y ∘ inl ∧ x ∘ inr = y ∘ inr := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  rintro ⟨u,v⟩
  funext i
  cases i with
  | inl i => exact congrFun u i
  | inr i => exact congrFun v i

omit [DecidableEq T] in
theorem table_system (a : Heads g) (v : Signals g K) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (x : Axes T I → K) (u : T → K) :
    table a v E F B *ᵥ x = Sum.elim u 0 ↔
      E *ᵥ (x ∘ inl) + F *ᵥ (pin a v *ᵥ (x ∘ inr)) = u ∧
      (pin a v)ᵀ *ᵥ mom (flow F B (x ∘ inl) (pin a v *ᵥ (x ∘ inr))) = hinge a v *ᵥ (x ∘ inr) := by
  rw [table,fromBlocks_mulVec,sum_parts]
  simp only [elim_comp_inl,elim_comp_inr,sub_mulVec,neg_mulVec,transpose_mul,← mulVec_mulVec]
  apply and_congr_right
  intro _
  change _ ↔ (pin a v)ᵀ *ᵥ (-(Fᵀ *ᵥ (x ∘ inl)) - B *ᵥ (pin a v *ᵥ (x ∘ inr))) = _
  rw [mulVec_sub,mulVec_neg,← add_sub_assoc,sub_eq_zero,sub_eq_add_neg]

theorem Lines.clear (l : Lines a v P) :
    IsUnit (table a v E F B).det ↔ Clear E F B (direct g P) := by
  have e : (Sum.elim (0 : T → K) (0 : I ⊕ I → K)) = 0 := by
    funext i; cases i <;> rfl
  rw [unit_iff]
  constructor
  · intro y t z w p
    obtain ⟨s,k,b⟩ := l.on.mp p
    change z = _ at k
    subst z
    have q := y (Sum.elim t s) (e ▸ (table_system ..).mpr ⟨w,b⟩)
    have q' := sum_parts.mp q
    change t = 0 ∧ s = 0 at q'
    rw [q'.2,mulVec_zero]
    exact ⟨q'.1,rfl⟩
  intro d y k
  have m := (table_system a v E F B y 0).mp (k.trans e.symm)
  obtain ⟨t,z⟩ := d _ _ m.1 (l.on.mpr ⟨y ∘ inr,rfl,m.2⟩)
  refine sum_parts.mpr ⟨t,l.zero rfl m.2 ?_⟩
  rw [t,z,flow,mulVec_zero,mulVec_zero,neg_zero,sub_zero]
  funext i; cases i <;> rfl

omit [DecidableEq T] in
theorem Clear.coordinate (J : Finset V) :
    Clear E F B (graph J 0) ↔ Reg (border E F B) (univ.disjSum J) := by
  have w (x : T ⊕ V → K) : Null (border E F B) (univ.disjSum J) x ↔
      E *ᵥ (x ∘ inl) + F *ᵥ (x ∘ inr) = 0 ∧
        On (graph J 0) (flow F B (x ∘ inl) (x ∘ inr)) := by
    have z : mv (border E F B) x = Sum.elim
        (E *ᵥ (x ∘ inl) + F *ᵥ (x ∘ inr))
        (-(Fᵀ *ᵥ (x ∘ inl)) - B *ᵥ (x ∘ inr)) := by
      change border E F B *ᵥ x = _
      rw [border,fromBlocks_mulVec,neg_mulVec,neg_mulVec,sub_eq_add_neg]
    rw [coord_on]
    constructor
    · rintro ⟨a,b⟩
      rw [z] at b
      exact ⟨funext fun i => b (inl i) (by simp),
        fun i n => a (inr i) (by simpa using n),fun i m => b (inr i) (by simpa using m)⟩
    rintro ⟨e,p,y⟩
    constructor
    · rintro (i|i) n
      · simp at n
      exact p i (by simpa using n)
    rw [z]
    rintro (i|i) m
    · exact congrFun e i
    exact y i (by simpa using m)
  constructor
  · intro d x u
    obtain ⟨e,p⟩ := (w _).mp u
    exact congrFun (show x = 0 from sum_parts.mpr (d _ _ e p))
  intro d t z e p
  exact sum_parts.mp (show Sum.elim t z = 0 from funext (d _ ((w _).mpr ⟨e,p⟩)))

end
end FastLDMI.DTree
