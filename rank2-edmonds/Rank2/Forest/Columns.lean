import Rank2.Forest.Atlas

/-! Reading any column of the projected table uses at most two columns
of its unprojected table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Atlas
open Internal

variable {m : ℕ} {I J H K : Type} [Field K] [Fintype H]
    {F : Atlas m H} {C : Mid m K} {b : Right m K} {a : Left m K}
    {R : Matrix (Line m) J K}
    {M : Matrix I (Line m) K} {p : Line m} {i : I}

theorem Valid.excluded (h : F.Valid C b R) (t : H) (ht : F.selected t = false) :
    F.Q C b * mask (F.set t) K = mask (F.set t) K := by
  have hh (i : F.Chosen) : (F.pieces C b i).output * mask (F.set t) K = 0 :=
    (h.family.supported i).erased (h.apart i t (by
      intro he
      have hs := i.property
      rw [he,ht] at hs
      contradiction))
  rw [Q,projection,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.add_mul,
    mask_orth (h.passive_disjoint t),mask_orth (h.blocked_disjoint t),Matrix.sum_mul,
    Finset.sum_eq_zero (fun i _ => hh i),zero_add,zero_add,sub_zero]

theorem Valid.selected (h : F.Valid C b R) (t : F.Chosen) :
    F.Q C b * mask (F.set t) K =
      mask (F.set t) K - spike (F.outPivot t) (((F.tree t).predicted C b) () (F.outPivot t))⁻¹ *
        (F.tree t).predicted C b := h.family.right t

theorem Valid.raw_entry (h : F.Valid C b R) {t : H} (ht : F.selected t = false)
    (hp : F.set t p.1 = true) :
    (M * F.Q C b) i p = M i p := by
  have he := congrArg (fun N => (M*N) i p) (h.excluded t ht)
  simpa only [← Matrix.mul_assoc,mul_mask,hp,↓reduceIte] using he

theorem Valid.active_entry (h : F.Valid C b R) {t : F.Chosen} (hp : F.set t p.1 = true) :
    (M * F.Q C b) i p = M i p -
      M i (F.outPivot t) * (((F.tree t).predicted C b) () (F.outPivot t))⁻¹ *
        (F.tree t).predicted C b () p := by
  have he := congrArg (fun N => (M*N) i p) (h.selected t)
  simpa only [Matrix.mul_sub,← Matrix.mul_assoc,mul_mask,hp,↓reduceIte,
    Matrix.sub_apply,mul_unit,mul_spike] using he

theorem Valid.zero_entry (h : F.Valid C b R) (hp : F.active p.1 = false) :
    (M * F.Q C b) i p = 0 := by
  rcases h.exhausted _ hp with hp'|hp'
  · have he := congrArg (fun N => (M*N) i p) h.family.erase'
    simpa only [Q,← Matrix.mul_assoc,mul_mask,hp',↓reduceIte,
      Matrix.mul_zero,Matrix.zero_apply] using he
  · have he := congrArg (fun N => (M*N) i p) h.blocked_erased
    simpa only [← Matrix.mul_assoc,mul_mask,hp',↓reduceIte,
      Matrix.mul_zero,Matrix.zero_apply] using he

theorem Valid.hit (h : F.Valid C b R) (he : (M * F.Q C b) i p ≠ 0) :
    ∃ t, F.set t p.1 = true :=
  h.cover _ (by cases hx : F.active p.1; exact (he (h.zero_entry hx)).elim; rfl)

theorem Valid.on_tree (h : F.Valid C b R) (t : F.Chosen) :
    (∀ p : Line m, F.set t p.1 = true → (a * F.Q C b) () p = 0) ↔
    ∃ x : K, ∀ i, F.set t i = true → row a i = x • row ((F.tree t).predicted C b) i := by
  let A := (F.tree t).predicted C b
  let q := F.outPivot t
  constructor
  · intro hz
    refine ⟨a () q * (A () q)⁻¹,?_⟩
    intro i hi
    ext ⟨⟩ j
    have hh := hz (i,j) hi
    rw [h.active_entry (t := t) hi,sub_eq_zero] at hh
    exact hh
  · rintro ⟨x,hx⟩ p hp
    have he (u : Line m) (hu : F.set t u.1 = true) : a () u = x * A () u :=
      congrArg (fun z : Cov K => z () u.2) (hx _ hu)
    rw [h.active_entry (t := t) hp,he p hp,he q (h.pivot t).1]
    change x * A () p - x * A () q * (A () q)⁻¹ * A () p = 0
    have hn : A () q ≠ 0 := (h.pivot t).2
    rw [mul_assoc x, mul_inv_cancel₀ hn,mul_one,sub_self]

end Rank2.Forest.Atlas
