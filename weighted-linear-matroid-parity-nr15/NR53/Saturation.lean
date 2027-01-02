import NR53.PostedMove

/-! At saturation the confirmed directions inside a wide group
span its entire entry hyperplane. Restrict a test row to the group,
normalize it to vanish on the passive axis, and use completeness. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}

section

def atGroup (R : Hubs D H) (M : Table F H I) (L : Posted F I) (k : H) (z : I → F) :=
  ∀ i, L.used i → R.leader M (R.ofAxis i) = k → z ⬝ᵥ L.v i = 0

def generated (R : Hubs D H) (M : Table F H I) (L : Posted F I) (k : H) (x : I → F) :=
  ∀ z, R.atGroup M L k z → z ⬝ᵥ x = 0

structure Sealed (E : R.Resolution) (M : Table F H I) (L : Posted F I) : Prop extends
    Ledger E M L where
  all : ∀ i, R.permits M i → L.used i
  between : ∀ i, L.used i → ∀ j, L.used j → M (R.ofAxis i) ≠ M (R.ofAxis j) →
    L.v i ⬝ᵥ D.B *ᵥ L.v j = 0
  untouched : ∀ i, ¬(M (R.ofAxis i)).live → D.c i = 0 ∧
    ∀ j, L.used j → (D.B *ᵥ L.v j) i = 0

theorem Board.lookup (b : Board E M) (e : R.leader M l = k) : M l = M k :=
  (b.anchor l).symm.trans (congrArg M e)

namespace Sealed
variable (s : Sealed E M L)
include s

theorem restrict (h : R.atGroup M L k z) :
    L.Orth (slice (R.leader M ∘ R.ofAxis) k z) := by
  intro i u
  have e : slice (R.leader M ∘ R.ofAxis) k (L.v i) =
      if R.leader M (R.ofAxis i) = k then L.v i else 0 := by
    ext j
    by_cases p : L.v i j = 0
    · simp [slice,p,ite_apply]
    · have q : R.leader M (R.ofAxis j) = R.leader M (R.ofAxis i) :=
        congrArg (fun c : Cell F I => R.ofAxis c.pin) (s.inner _ u _ p)
      simp only [slice,Function.comp_apply,q,ite_apply,Pi.zero_apply]
  rw [slice_dot,e]
  split
  next p => exact h i u p
  · exact dotProduct_zero _

theorem wide (a : (M k).wide) (h : R.On (R.leader M) k x)
    (q : (M k).entry ⬝ᵥ x = 0) : R.generated M L k x := by
  intro z b
  let c := z (M k).pin / (M k).entry (M k).pin
  let y := z - c • (M k).entry
  have m : R.atGroup M L k y := by
    intro i p e
    have v := s.gate i p
    rw [s.board.lookup e] at v
    unfold y
    rw [sub_dotProduct,smul_dotProduct,
      b i p e,v,smul_zero,sub_zero]
  have d : slice (R.leader M ∘ R.ofAxis) k y = 0 := by
    apply s.basis _ (s.restrict m)
    intro i p
    rw [slice,Function.comp_apply]
    split
    next e =>
      have u : i = (M k).pin := by
        by_contra w
        apply p
        apply s.all
        simp only [Hubs.permits]
        rw [s.board.lookup e,ite_eq_left a]
        exact ⟨s.board.touched _ a,w⟩
      rw [u]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (s.board.nonzero _ (s.board.touched _ a))).symm
    · rfl
  have e : slice (R.leader M ∘ R.ofAxis) k x = x := by
    ext i
    by_cases t : R.leader M (R.ofAxis i) = k
    · simp [slice,t]
    · simp [slice,t,h i t]
  have w := congrArg (fun a => a ⬝ᵥ x) d
  rw [slice_dot,e,zero_dotProduct] at w
  unfold y at w
  rwa [sub_dotProduct,smul_dotProduct,q,smul_zero,sub_zero] at w

end Sealed

end

/-! At termination, the certified directions span exactly the
space of responses. This entails the one-source test against every
possible terminal row, including in characteristic two. -/
section

def band (R : Hubs D H) (M : Table F H I) (L : Posted F I) (k : H) (x : I → F) :=
  if (M k).live then R.generated M L k x else R.On (R.leader M) k x

namespace Sealed
variable (s : Sealed E M L)
include s

theorem low (t : (M k).live) (a : ¬(M k).wide) (b : F) :
    R.generated M L k (b • axis F (R.hub k)) := by
  have e := s.board.alone _ a
  have p : R.permits M (R.hub k) := by
    simp only [Hubs.permits,R.own,ite_eq_right a]
    exact ⟨t,trivial⟩
  intro z h
  have m := h _ (s.all _ p) (by rw [R.own,e])
  rw [s.narrow _ (s.all _ p) (by rwa [R.own])] at m
  rw [dotProduct_smul,m,smul_zero]

theorem thin (t : (M k).live) : R.Thin (R.leader M) k (R.band M L k) := by
  have e : R.band M L k = R.generated M L k := by ext; simp [band,t]
  rw [e]
  by_cases a : (M k).wide
  · exact Or.inl ⟨_,fun _ => s.wide a⟩
  · refine Or.inr ⟨k,?_,s.low t a⟩
    intro l p
    exact (s.board.alone l (by rwa [s.board.lookup p])).symm.trans p

theorem against (m : R.band M L k x)
    (v : R.atGroup M L k z)
    (d : ∀ i, ¬(M (R.ofAxis i)).live → z i = 0) :
    z ⬝ᵥ x = 0 := by
  unfold band at m
  split at m
  · exact m _ v
  next n =>
    apply sum_eq_zero
    intro i _
    by_cases e : R.leader M (R.ofAxis i) = k
    · rw [d i (by rwa [s.board.lookup e]),zero_mul]
    · rw [m i e,mul_zero]

theorem base (k : H) (x : I → F) (h : R.band M L k x) : D.c ⬝ᵥ x = 0 :=
  s.against h (fun i a _ => E.source _ (s.space i a)) (fun i a => (s.untouched i a).1)

theorem apart (k : H) (t : (M k).live) (l : H) (q : k ≠ l)
    (x : I → F) (h : R.band M L k x) (y : I → F) (m : R.band M L l y) :
    x ⬝ᵥ D.B *ᵥ y = 0 := by
  rw [band,ite_eq_left t] at h
  rw [dotProduct_comm]
  apply h
  intro i a e
  rw [dotProduct_comm,D.form.skew,neg_eq_zero,dotProduct_comm]
  refine s.against m ?_ (fun j b => (s.untouched j b).2 _ a)
  intro j b v
  rw [dotProduct_comm]
  apply s.between _ b _ a
  intro p
  apply q
  exact e.symm.trans ((congrArg (fun c : Cell F I => R.ofAxis c.pin) p.symm).trans v)

def upper : R.Envelope H :=
  R.envelope (R.leader M) (fun k => (M k).live) (R.band M L) s.base s.apart
    (fun _ => s.thin) (fun k n _ q => by rw [band,ite_eq_right n]; exact q)

variable [Fintype H]
theorem exact_test (z : I → F) : R.Blocks univ D.c z ↔ L.Orth z := by
  rw [blocks_iff]
  refine ⟨fun u i a => u _ (s.space _ a),?_⟩
  intro h x b
  apply s.upper.test b
  intro k t y m
  change (M k).live at t
  change R.band M L k y at m
  rw [band,ite_eq_left t] at m
  exact m z (fun i a _ => h i a)

theorem terminal (z : I → F) :
    (∃ T, R.success z T) ↔ ∃ i, L.used i ∧ z ⬝ᵥ L.v i ≠ 0 := by
  simpa [Blocks,Posted.Orth,inputRow,Family.inputRow] using not_congr (s.exact_test z)

end Sealed

end

end NR53.Skew.Hubs
