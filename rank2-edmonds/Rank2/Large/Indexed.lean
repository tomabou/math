import Rank2.Large.Keys
import Rank2.Large.BlockProgram

/-! Coordinate units for a labelled independent packing. The
projected tables are all left multiples of the original endpoint,
including after quotienting by an arbitrary set of moved labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Finset Module

structure Marking (X T C : Type) where
  tag : X → T
  colour : X → C

variable {X T C U I J K : Type} [Field K]
  [Fintype X] [Fintype T] [Fintype C] [Fintype U] [Fintype I] [Fintype J]
  [DecidableEq T] [DecidableEq U] [DecidableEq X] [DecidableEq C] [DecidableEq I]
  {l : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X} {W : Finset T}
  {L : Matrix I T K} {A Y : C × Bool → Matrix U T K} {F : C × Bool → Finset U}

def Identifies (k : Keys X U l) (M : Marking X T C) (S : Finset X)
    (Y : C × Bool → Matrix U T K) :=
  ∀ x ∈ S, ∀ b : Bool, (Y (M.colour x,b)).col (M.tag x) = (1 : Matrix U U K).col (k.key b x)

structure Indexed (k : Keys X U l) (M : Marking X T C) (S : Finset X) (L : Matrix I T K)
    (A : C × Bool → Matrix U T K) : Prop where
  locate : Identifies k M S A
  via : ∀ i, ∃ D : Matrix U I K, A i = D * L

def bucket (K : Type) [Field K] (k : Keys X U l) (cell : T → X)
    (B : Finset T) (b : Bool) : Matrix U B K :=
  (1 : Matrix U U K).submatrix id fun i => k.key b (cell i.val)

omit [Fintype X] [Fintype T] [Fintype C] [Fintype U]
    [DecidableEq X] [DecidableEq C] [DecidableEq I] in
theorem bucket_unit {x : X} {e : T} {cell : T → X} {B : Finset T}
    {Q : Matrix B I K} (he : e ∈ B) (hx : cell e = x) (hq : Q * pick L B = 1)
    (k : Keys X U l) (b : Bool) :
    (bucket K k cell B b * (Q*L)).col e = (1 : Matrix U U K).col (k.key b x) := by
  have hu : (Q*L).col e = (1 : Matrix B B K).col ⟨e,he⟩ := by
    rw [← hq,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col]
    rfl
  rw [col_mul_eq_mulVec_col,hu,← col_mul_eq_mulVec_col,Matrix.mul_one]
  subst x
  rfl

omit [Fintype X] [Fintype C] [Fintype U] [DecidableEq X] [DecidableEq C]
    [DecidableEq I] [Fintype T] in
theorem indexed_of_inverse {cell : T → X} {B : C → Finset T}
    {Q : ∀ c, Matrix (B c) I K}
    (h : ∀ x ∈ S, M.tag x ∈ B (M.colour x)) (hc : ∀ x ∈ S, cell (M.tag x) = x)
    (hq : ∀ c, Q c * pick L (B c) = 1) (k : Keys X U l) :
    Indexed k M S L (fun i => bucket K k cell (B i.1) i.2 * (Q i.1*L)) := by
  refine ⟨fun x hx b => bucket_unit (h x hx) (hc x hx) (hq _) k b,?_⟩
  exact fun i => ⟨bucket K k cell (B i.1) i.2 * Q i.1, (Matrix.mul_assoc ..).symm⟩

theorem Chart.keeps_basis {P : Matrix U U K} {V : Submodule K (U → K)}
    {J : Finset U} (hp : Chart P J V) {i : U} (hi : i ∉ J) :
    P *ᵥ (1 : Matrix U U K).col i = (1 : Matrix U U K).col i := by
  apply hp.fixes
  intro j hj
  have he : j ≠ i := by rintro rfl; exact hi hj
  exact Matrix.one_apply_ne he

omit [Fintype T] [DecidableEq T] [DecidableEq C] [DecidableEq I] in
theorem Indexed.keeps (h : Indexed k M S L A) (hp : Dense.State A Y F W)
    {D : Finset X} (hd : D ⊆ S) (hu : Disjoint D (k.suspects F)) :
    Identifies k M D Y := by
  obtain ⟨P,hP,hy⟩ := hp
  intro x hx b
  rw [hy,col_mul_eq_mulVec_col,h.locate _ (hd hx)]
  apply (hP _).keeps_basis
  intro he
  exact disjoint_left.mp hu hx ((k.suspect_iff _ _).mpr ⟨_,he⟩)

omit [DecidableEq U] [DecidableEq T] [Fintype T] in
theorem Chart.pass {P : Matrix U U K} {D : Matrix U I K}
    {Q : Matrix I I K} {Z : Finset U} {B : Finset I}
    (hp : Chart P Z (space (D*L) W)) (hq : Chart Q B (space L W)) :
    P*(D*L) = (P*D)*(Q*L) := by
  have he : P*D*Q = P*D := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have hu : D *ᵥ (Pi.single i 1 - Q *ᵥ Pi.single i 1) ∈ space (D*L) W := by
      rw [space_map]
      exact ⟨_,hq.carry _,rfl⟩
    have hs := hp.kills _ hu
    rw [Matrix.mulVec_sub,Matrix.mulVec_sub,sub_eq_zero] at hs
    exact hs.symm
  rw [← Matrix.mul_assoc (P*D),he,Matrix.mul_assoc]

omit [Fintype T] [Fintype C] [Fintype X] [DecidableEq T]
    [DecidableEq X] [DecidableEq C] in
theorem Indexed.via_chart (h : Indexed k M S L A) (hp : Dense.State A Y F W)
    {Q : Matrix I I K} {B : Finset I} (hq : Chart Q B (space L W)) (i : C × Bool) :
    ∃ D, Y i = D*(Q*L) := by
  obtain ⟨P,hP,hy⟩ := hp
  obtain ⟨D,hD⟩ := h.via i
  have he := hP i
  rw [hD] at he
  exact ⟨P i * D, by rw [hy,hD,he.pass hq]⟩

omit [DecidableEq U] [DecidableEq T] [Fintype T] [DecidableEq C] [Fintype C] in
theorem Dense.State.later {Y' : C × Bool → Matrix U T K}
    {F' : C × Bool → Finset U} {W' : Finset T} (h : State A Y F W)
    (h' : State A Y' F' W') (hw : W ⊆ W') (i : C × Bool) :
    ∃ D : Matrix U U K, Y' i = D * Y i := by
  obtain ⟨P,hP,hy⟩ := h
  obtain ⟨P',hP',hy'⟩ := h'
  refine ⟨P' i,?_⟩
  rw [hy,hy']
  ext j t
  exact congrFun (show (P' i * A i).col t = (P' i * (P i * A i)).col t by
    rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,
      (hP i).absorb (hP' i) (space_mono _ hw)]) j

end Rank2.Large
