import FastLDMI.Blocking.Candidates

/-!
The abstract invariant of the sparse graph sweep. In each layer, live
components must stay connected and each dead vertex touching a live
component must keep some live neighbour. Edges always carry genuine
witnesses. These three conditions suffice for every linear test (B8).
-/

namespace FastLDMI.Blocking.Forest
open Root

abbrev Graph (X : Type) := X → X → Prop

inductive Chain {X : Type} (L : X → Prop) (G : Graph X) : Graph X where
  | here {x} (h : L x) : Chain L G x x
  | step {x y} (hx : L x) (hy : L y) (e : G x y) : Chain L G x y
  | rev {x y} (p : Chain L G x y) : Chain L G y x
  | join {x y z} (p : Chain L G x y) (q : Chain L G y z) : Chain L G x z

structure Covers {X : Type} (L : X → Prop) (F G : Graph X) : Prop where
  exact : ∀ ⦃x y⦄, F x y → G x y
  connected : ∀ ⦃x y⦄, G x y → L x → L y → Chain L F x y
  dead : ∀ ⦃x y⦄, G x y → ¬L x → L y → ∃ z, L z ∧ F x z

variable {X I K : Type} {L : X → Prop} {F G H : Graph X} {x y : X}

theorem Chain.ends (p : Chain L F x y) : L x ∧ L y := by
  induction p with
  | here h => exact ⟨h,h⟩
  | step hx hy => exact ⟨hx,hy⟩
  | rev _ ih => exact ih.symm
  | join _ _ ih ik => exact ⟨ih.1,ik.2⟩

theorem Covers.transport (h : Covers L F G) (p : Chain L G x y) : Chain L F x y := by
  induction p with
  | here hx => exact .here hx
  | step hx hy e => exact h.connected e hx hy
  | rev _ ih => exact .rev ih
  | join _ _ ih ik => exact .join ih ik

theorem Covers.trans (a : Covers L F G) (b : Covers L G H) : Covers L F H where
  exact _ _ e := b.exact (a.exact e)
  connected _ _ e hx hy := a.transport (b.connected e hx hy)
  dead _ _ e hx hy := by
    obtain ⟨_,hz,w⟩ := b.dead e hx hy
    exact a.dead w hx hz

theorem Covers.refl (L : X → Prop) (G : Graph X) : Covers L G G where
  exact _ _ e := e
  connected _ _ e hx hy := .step hx hy e
  dead _ _ e _ hy := ⟨_,hy,e⟩

variable [Field K] {B : I → X → K} {A : I → Prop}

def live (A : I → Prop) (B : I → X → K) (x : X) := ∃ i, A i ∧ B i x ≠ 0

def Eqn (A : I → Prop) (B : I → X → K) (z : X → K) (x y : X) :=
  ∀ i, A i → B i x * z y = B i y * z x

def Satisfies (A : I → Prop) (B : I → X → K) (G : Graph X) (z : X → K) :=
  ∀ ⦃x y⦄, G x y → Eqn A B z x y

variable {z : X → K}

theorem no_live (h : ¬live A B x) (i : I) (hi : A i) : B i x = 0 :=
  not_ne_iff.mp fun e => h ⟨i,hi,e⟩

theorem Eqn.symm (e : Eqn A B z x y) : Eqn A B z y x := fun i hi => (e i hi).symm

theorem Eqn.into {w : X} (e : Eqn A B z x y) (f : Eqn A B z y w)
    (hy : live A B y) : Eqn A B z x w := by
  obtain ⟨j,hj,nz⟩ := hy
  intro i hi
  by_cases s : z y = 0
  · have h := e j hj
    have k := f j hj
    rw [s,mul_zero,zero_eq_mul] at h
    rw [s,mul_zero,mul_eq_zero] at k
    rw [h.resolve_left nz,k.resolve_left nz,mul_zero,mul_zero]
  apply mul_left_cancel₀ s
  linear_combination z w * (e i hi) + z x * (f i hi)

theorem Satisfies.path (h : Satisfies A B F z) (p : Chain (live A B) F x y) :
    Eqn A B z x y := by
  induction p with
  | here => exact fun _ _ => rfl
  | step _ _ e => exact h e
  | rev _ ih => exact ih.symm
  | join p _ ih ik => exact ih.into ik p.ends.2

theorem Covers.force (h : Covers (live A B) F G) (s : Satisfies A B F z)
    (e : G x y) (hx : ¬live A B x) (hy : live A B y) : z x = 0 := by
  obtain ⟨w,⟨i,hi,nz⟩,r⟩ := h.dead e hx hy
  have a := s r i hi
  rw [no_live hx i hi,zero_mul,zero_eq_mul] at a
  exact a.resolve_left nz

theorem Covers.tests (h : Covers (live A B) F G) (rev : ∀ ⦃x y⦄, G x y → G y x)
    (z : X → K) : Satisfies A B F z ↔ Satisfies A B G z := by
  refine ⟨?_,fun w _ _ e => w (h.exact e)⟩
  intro s x y e
  by_cases hx : live A B x
  · by_cases hy : live A B y
    · exact s.path (h.connected e hx hy)
    intro i hi
    rw [h.force s (rev e) hy hx,no_live hy i hi,mul_zero,zero_mul]
  intro i hi
  rw [no_live hx i hi,zero_mul]
  by_cases hy : live A B y
  · rw [h.force s e hx hy,mul_zero]
  rw [no_live hy i hi,zero_mul]

end FastLDMI.Blocking.Forest
