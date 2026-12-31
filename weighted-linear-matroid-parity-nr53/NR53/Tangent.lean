import NR53.Generic

/-! Generic single-coordinate variations produce the first and the
mixed response directions. These are exact finite identities. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Family
open Matrix Finset Filter

section
variable {F I U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  (D : Family F I U) (t : U → F)

def dirAt (i : U) := D.J i *ᵥ D.row t
def change (i : U) := D.formAt t *ᵥ D.dirAt t i
def mixed (i j : U) := D.J i *ᵥ D.change t j + D.J j *ᵥ D.change t i

structure Change (i : U) (a : F) (u : U → F) : Prop where
  regular : D.Generic u
  same : D.live u = D.live t
  pass : D.pass u = D.pass t + a • (D.pass t * D.J i * D.formAt t)
  form : D.formAt u = D.formAt t + a • (D.formAt t * D.J i * D.formAt t)
  out : D.out u = D.out t + a • (D.pass t *ᵥ D.dirAt t i)
  row : D.row u = D.row t + a • D.change t i

variable {D t} {i j : U} {a : F} {u : U → F}

theorem Generic.change (h : D.Generic t) (i : U) :
    ∀ᶠ a in cofinite, ∃ u, D.Change t i a u := by
  classical
  obtain ⟨b,eq⟩ := (D.dir i).loop h.good.altP
  have reg := h.1.vary i b
  have pos := (Poly.affine 1 b).nz (t := 0) (by simp)
  have p : ∀ᶠ a : F in cofinite, ∀ e ∈ D.live t,
      D.read (D.formAt t+a • (D.formAt t * D.J i * D.formAt t))
        (D.row t+a • D.change t i) e ≠ 0 := by
    apply (eventually_all_finite (D.live t).toFinite).mpr
    intro e he
    apply (D.poly_read _ _ _ _ e).nz (t := 0)
    simpa only [live,Set.mem_ofPred_eq,zero_smul,add_zero] using he
  refine (reg.and (pos.and p)).mono ?_
  rintro a ⟨r,z,l⟩
  let v := t + Pi.single i (a/(1+a*b))
  have e : D.L v = D.L t + (a/(1+a*b)) • D.J i := by
    simp only [L,v,D.part_move,mem_univ,ite_true]

  obtain ⟨_,m,q,f⟩ := h.good.shift (D.dir i).alt eq (div_mul_cancel₀ a z)
  have mat : D.formAt v = D.formAt t+a • (D.formAt t*D.J i*D.formAt t) :=
    by unfold formAt; rw [e,q]
  have row : D.row v = D.row t+a • D.change t i := by
    unfold row; rw [e,(f D.c).2]; rfl
  have sub : D.live t ⊆ D.live v := by
    intro x hx
    change D.read (D.formAt v) (D.row v) x ≠ 0
    rw [mat,row]; exact l x hx
  have same : D.live v = D.live t := (h.2 _ r sub).antisymm sub
  have gen : D.Generic v := by
    refine ⟨r,?_⟩; rw [same]; exact h.2
  refine ⟨v,gen,same,?_,mat,?_,row⟩
  · unfold pass; rw [e,m]; rfl
  · unfold out; rw [e,(f D.c).1]; rfl

theorem Change.nz (g : D.Change t i a u) (k : I) :
    D.row u k ≠ 0 ↔ D.row t k ≠ 0 := by
  change (Sum.inl k ∈ D.live u) ↔ (Sum.inl k ∈ D.live t)
  rw [g.same]

theorem Change.edge (g : D.Change t i a u) (j k : U) :
    D.pair (D.formAt u) (D.row u) j k ≠ 0 ↔
      D.pair (D.formAt t) (D.row t) j k ≠ 0 := by
  change (Sum.inr (j,k) ∈ D.live u) ↔ (Sum.inr (j,k) ∈ D.live t)
  rw [g.same]

theorem Change.tangent (g : D.Change t i a u) (j : U) (V W : Matrix I I F)
    (e : W = V+a • (V*D.J i*D.formAt t)) :
    W *ᵥ D.dirAt u j = V *ᵥ D.dirAt t j +
      a • (V *ᵥ D.mixed t i j +
        a • ((V*D.J i*D.formAt t) *ᵥ (D.J j *ᵥ D.change t i))) := by
  rw [e,dirAt,g.row,mulVec_add,mulVec_smul,add_mulVec,smul_mulVec,
    mulVec_add,mulVec_smul,mulVec_add,mulVec_smul,mixed,mulVec_add]
  simp only [dirAt,change,← mulVec_mulVec,smul_add]
  abel

theorem Generic.zero [Infinite F] (h : D.Generic t) {k : I} (z : D.row t k = 0) (i : U) :
    D.change t i k = 0 := by
  apply ev_slope (a := D.row t k)
  refine (h.change i).mono ?_
  rintro a ⟨v,g⟩
  have q := not_ne_iff.mp (mt (g.nz k).mp (not_not.mpr z))
  rw [g.row] at q
  exact q

end

/-! P.4.6. First and mixed directions belong to the span of
responses, after multiplication by M. We use the annihilator
description so the assertion can be applied to a given test row. -/
section
variable {F I U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  (D : Family F I U)

def Annihilates (z : I → F) := ∀ t, D.Firm t → z ⬝ᵥ D.out t = 0

def Generates (t : U → F) (x : I → F) : Prop :=
  ∀ z, (∀ i, z ⬝ᵥ D.dirAt t i = 0) → (∀ i j, z ⬝ᵥ D.mixed t i j = 0) →
    z ⬝ᵥ x = 0

variable {D} {t : U → F} {x z : I → F}

theorem Generates.act (e : D.Generates t x) {V : Matrix I I F} {z : I → F}
    (a : ∀ i, z ⬝ᵥ V *ᵥ D.dirAt t i = 0) (b : ∀ i j, z ⬝ᵥ V *ᵥ D.mixed t i j = 0) :
    z ⬝ᵥ V *ᵥ x = 0 := by
  simp only [dotProduct_mulVec] at a b ⊢
  exact e _ a b

variable [Infinite F]

theorem Generic.first (h : D.Generic t) (k : D.Annihilates z) (i : U) :
    z ⬝ᵥ D.pass t *ᵥ D.dirAt t i = 0 := by
  apply ev_slope (a := z ⬝ᵥ D.out t)
  refine (h.change i).mono ?_
  rintro a ⟨v,g⟩
  have e := k v g.regular.1
  rw [g.out,dotProduct_add,dotProduct_smul,smul_eq_mul] at e
  exact e

theorem Generic.second (h : D.Generic t) (k : D.Annihilates z) (i j : U) :
    z ⬝ᵥ D.pass t *ᵥ D.mixed t i j = 0 := by
  apply ev_quadratic (a := z ⬝ᵥ D.pass t *ᵥ D.dirAt t j)
    (c := z ⬝ᵥ (D.pass t*D.J i*D.formAt t) *ᵥ (D.J j *ᵥ D.change t i))
  refine (h.change i).mono ?_
  rintro a ⟨v,g⟩
  have e := g.regular.first k j
  rw [g.tangent j _ _ g.pass] at e
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at e
  exact e

theorem Generic.in_span (h : D.Generic t) (k : D.Annihilates z) (e : D.Generates t x) :
    z ⬝ᵥ D.pass t *ᵥ x = 0 := e.act (h.first k) (h.second k)

theorem Generic.zero_mixed (h : D.Generic t) {k : I} (p : D.row t k = 0) (i j : U) :
    (D.formAt t *ᵥ D.mixed t i j) k = 0 := by
  apply ev_quadratic (a := D.change t j k)
    (c := ((D.formAt t*D.J i*D.formAt t) *ᵥ (D.J j *ᵥ D.change t i)) k)
  refine (h.change i).mono ?_
  rintro a ⟨v,g⟩
  have q := not_ne_iff.mp (mt (g.nz k).mp (not_not.mpr p))
  have e := g.regular.zero q j
  change (D.formAt v *ᵥ D.dirAt v j) k = 0 at e
  rw [g.tangent j _ _ g.form] at e
  exact e

theorem Generic.zero_all (h : D.Generic t) {k : I} (p : D.row t k = 0)
    (e : D.Generates t x) : (D.formAt t *ᵥ x) k = 0 :=
  e (D.formAt t k) (h.zero p) (h.zero_mixed p)

end

end NR53.Skew.Family
