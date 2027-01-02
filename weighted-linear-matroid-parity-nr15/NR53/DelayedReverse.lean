import NR53.Saturation

/-! P.20. A permission set refers to the original input pairs. Its ambient coordinate space is kept distinct from the coordinates of any particular selection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

def Inside (A : Set I) (x : I → F) := ∀ i, i ∉ A → x i = 0

def Allows (R : Hubs D H) (A : Set I) (S : Finset U) :=
  ∀ j ∈ S, R.tip j ∈ A ∧ R.hub (R.tag j) ∈ A

theorem selected (h : Allows R A S) (s : T ⊆ S) (i : Ports T) :
    R.port T i ∈ A := by
  rcases i with ⟨i,b⟩
  cases b
  · exact (h i (s i.property)).1
  · exact (h i (s i.property)).2

theorem inside_embed (h : Allows R A S) (s : T ⊆ S) (x : Ports T → F) :
    Inside A (embed (R.port T) x) := by
  intro i p
  rw [embed,Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  have a : i ≠ R.port T j := by rintro rfl;exact p (selected h s j)
  simp [axis,a]

theorem blocks [Fintype H] (h : Allows R A S) (μ : H → H) (live : H → Prop)
    (V : H → (I → F) → Prop)
    (s : ∀ g x, Inside A x → V g x → D.c ⬝ᵥ x = 0)
    (c : ∀ g, live g → ∀ l, g ≠ l → ∀ x, Inside A x → V g x →
      ∀ y, Inside A y → V l y → x ⬝ᵥ D.B *ᵥ y = 0)
    (a : ∀ g, live g → R.Thin μ g (fun x => Inside A x → V g x))
    (b : ∀ g, ¬live g → ∀ x, R.On μ g x → V g x)
    (v : ∀ g, live g → ∀ x, V g x → z ⬝ᵥ x = 0) :
    R.Blocks S D.c z := by
  intro T p u
  have f : R.success z T := u
  have eqn (g) : ∃ r : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → r i = 0) ∧
      (r ≠ 0 → live g) ∧ ∀ x : Ports T → F, (∀ i, μ (R.ofAxis (R.port T i)) ≠ g → x i = 0) →
        r ⬝ᵥ x = 0 → V g (embed (R.port T) x) := by
    by_cases e : live g
    · obtain ⟨r,d,l⟩ := (a g e).equation f.inj
      exact ⟨r,d,fun _ => e,fun x y t => l x y t (inside_embed h p x)⟩
    · exact ⟨0,fun _ _ => rfl,fun n => (n rfl).elim,fun _ y _ => b g e _ (embed_region y)⟩
  choose r d l w using eqn
  let P : Panels F (Ports T) H := ⟨fun i => μ (R.ofAxis (R.port T i)),r,d⟩
  have e : P.EvenGroups := fun g => R.port_even T μ g
  have m (g) (x) (p : P.Local g x) : V g (embed (R.port T) x) :=
    w _ _ p.1 p.2
  refine P.upper (D.form.pull (R.port T)) e (c := D.c ∘ R.port T)
    (z := z ∘ R.port T) ?_ ?_ ?_ f
  · intro g x y
    rw [← dot_embed];exact s _ _ (inside_embed h p _) (m _ _ y)
  · intro g t x y
    rw [← dot_embed];exact v _ (l g t) _ (m _ _ y)
  · intro g t k n x y z u
    rw [← embed_pair]
    exact c _ (l g t) _ n _ (inside_embed h p _) (m _ _ y)
      _ (inside_embed h p _) (m _ _ u)

/-! Local conditions when all currently permitted candidates and their notifications have been exhausted. An untouched forbidden coordinate is not constrained. -/
section

structure Quiet (R : Hubs D H) (M : Table F H I) (L : Posted F I) (A : Set I) : Prop where
  anchor : ∀ k, M (R.leader M k) = M k
  alone : ∀ k, ¬(M k).wide → R.leader M k = k
  touched : ∀ k, (M k).wide → (M k).live
  nonzero : ∀ k, (M k).live → (M k).entry (M k).pin ≠ 0
  inner : ∀ i, L.used i → ∀ j, L.v i j ≠ 0 → M (R.ofAxis j) = M (R.ofAxis i)
  gate : ∀ i, L.used i → (M (R.ofAxis i)).entry ⬝ᵥ L.v i = 0
  basis : L.Complete
  narrow : ∀ i, L.used i → ¬(M (R.ofAxis i)).wide → L.v i = axis F i
  source : ∀ i, L.used i → D.c ⬝ᵥ L.v i = 0
  between : ∀ i, L.used i → ∀ j, L.used j → M (R.ofAxis i) ≠ M (R.ofAxis j) →
    L.v i ⬝ᵥ D.B *ᵥ L.v j = 0
  free : ∀ i ∈ A, ¬(M (R.ofAxis i)).live → D.c i = 0 ∧
    ∀ j, L.used j → (D.B *ᵥ L.v j) i = 0
  inside : ∀ i, L.used i → Inside A (L.v i)
  ready : ∀ i ∈ A, R.permits M i → L.used i
  hub : ∀ k, (M k).live → ¬(M k).wide → R.hub k ∈ A

namespace Quiet
variable (s : Quiet R M L A)
include s

theorem lookup (h : R.leader M l = k) : M l = M k :=
  (s.anchor l).symm.trans (congrArg M h)

def mask (A : Set I) (z : I → F) := fun i => if i ∈ A then z i else 0

omit s in
theorem mask_dot (m : Inside A x) : mask A z ⬝ᵥ x = z ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  by_cases e : i ∈ A
  · simp [mask,e]
  · simp [m i e]

end Quiet

end

/-! Restrict a test functional to the allowed coordinates after eliminating its value on the remaining passive axis. This proves P.20.1 in every activated group of the first type. -/
namespace Quiet
variable (s : Quiet R M L A)

section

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

theorem wide (mA : Inside A x) (a : (M k).wide) (h : R.On (R.leader M) k x)
    (q : (M k).entry ⬝ᵥ x = 0) : R.generated M L k x := by
  intro z b
  let c := z (M k).pin / (M k).entry (M k).pin
  let y := mask A (z - c • (M k).entry)
  have m : R.atGroup M L k y := by
    intro i p e
    have v := s.gate i p
    rw [s.lookup e] at v
    unfold y
    rw [mask_dot (s.inside i p),sub_dotProduct,smul_dotProduct,
      b i p e,v,smul_zero,sub_zero]
  have d : slice (R.leader M ∘ R.ofAxis) k y = 0 := by
    apply s.basis _ (s.restrict m)
    intro i p
    rw [slice,Function.comp_apply]
    split
    next e =>
      by_cases o : i ∈ A
      · have u : i = (M k).pin := by
          by_contra w
          apply p
          apply s.ready _ o
          simp only [Hubs.permits]
          rw [s.lookup e,ite_eq_left a]
          exact ⟨s.touched _ a,w⟩
        rw [show y i = (z - c • (M k).entry) i from ite_eq_left o,u]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ (s.nonzero _ (s.touched _ a))).symm
      · exact ite_eq_right o
    · rfl
  have e : slice (R.leader M ∘ R.ofAxis) k x = x := by
    ext i
    by_cases t : R.leader M (R.ofAxis i) = k
    · simp [slice,t]
    · simp [slice,t,h i t]
  have w := congrArg (fun a => a ⬝ᵥ x) d
  rw [slice_dot,e,zero_dotProduct] at w
  unfold y at w
  rwa [mask_dot mA,sub_dotProduct,smul_dotProduct,q,smul_zero,sub_zero] at w

end

/-! Scan lemma 2. Test every permitted principal selection on the panels of the current groups. The response span for the permitted pairs is contained in the confirmed span. No membership of a confirmed vector in the restricted response span is used. -/
section

include s

theorem low (t : (M k).live) (a : ¬(M k).wide) (b : F) :
    R.generated M L k (b • axis F (R.hub k)) := by
  have e := s.alone _ a
  have p : R.permits M (R.hub k) := by
    simp only [Hubs.permits,R.own,ite_eq_right a]
    exact ⟨t,trivial⟩
  intro z h
  have m := h _ (s.ready _ (s.hub _ t a) p) (by rw [R.own,e])
  rw [s.narrow _ (s.ready _ (s.hub _ t a) p) (by rwa [R.own])] at m
  rw [dotProduct_smul,m,smul_zero]

theorem thin (t : (M k).live) : R.Thin (R.leader M) k (fun x => Inside A x → R.band M L k x) := by
  have e : R.band M L k = R.generated M L k := by ext; simp [band,t]
  rw [e]
  by_cases a : (M k).wide
  · exact Or.inl ⟨_,fun _ p y mA => s.wide mA a p y⟩
  · refine Or.inr ⟨k,?_,fun b _ => s.low t a b⟩
    intro l p
    exact (s.alone l (by rwa [s.lookup p])).symm.trans p

theorem against (mA : Inside A x) (m : R.band M L k x)
    (v : R.atGroup M L k z)
    (d : ∀ i ∈ A, ¬(M (R.ofAxis i)).live → z i = 0) :
    z ⬝ᵥ x = 0 := by
  unfold band at m
  split at m
  · exact m _ v
  next n =>
    apply sum_eq_zero
    intro i _
    by_cases a : i ∈ A
    · by_cases e : R.leader M (R.ofAxis i) = k
      · rw [d i a (by rwa [s.lookup e]),zero_mul]
      · rw [m i e,mul_zero]
    · rw [mA i a,mul_zero]

theorem base (k : H) (x : I → F) (mA : Inside A x) (h : R.band M L k x) : D.c ⬝ᵥ x = 0 :=
  s.against mA h (fun i a _ => s.source i a) (fun i e a => (s.free i e a).1)

theorem apart (k : H) (t : (M k).live) (l : H) (q : k ≠ l)
    (x : I → F) (_ : Inside A x) (h : R.band M L k x) (y : I → F) (mA : Inside A y) (m : R.band M L l y) :
    x ⬝ᵥ D.B *ᵥ y = 0 := by
  rw [band,ite_eq_left t] at h
  rw [dotProduct_comm]
  apply h
  intro i a e
  rw [dotProduct_comm,D.form.skew,neg_eq_zero,dotProduct_comm]
  refine s.against mA m ?_ (fun j e b => (s.free j e b).2 _ a)
  intro j b v
  rw [dotProduct_comm]
  apply s.between _ b _ a
  intro p
  apply q
  exact e.symm.trans ((congrArg (fun c : Cell F I => R.ofAxis c.pin) p.symm).trans v)

variable [Fintype H]

theorem test (p : Allows R A S) (b : L.Orth z) : R.Blocks S D.c z := by
  apply blocks p (R.leader M) (fun k => (M k).live) (R.band M L) s.base s.apart
    (fun _ => s.thin) (fun k n _ q => by rw [band,ite_eq_right n];exact q)
  intro k t x m
  rw [band,ite_eq_left t] at m
  exact m _ (fun i a _ => b i a)

theorem upper (p : Allows R A S) :
    R.W S D.c ≤ Submodule.span F (L.v '' {i | L.used i}) := by
  intro x a
  apply submodule_test
  intro z t
  exact a z (s.test p (fun i y => t _ (Submodule.subset_span ⟨i,y,rfl⟩)))

end

end Quiet

end Delayed

end NR53.Skew.Hubs
