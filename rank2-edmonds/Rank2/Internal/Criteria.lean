import Rank2.Internal.Orbit

/-! A bounded local certificate of failure. If the initial test fails
then two seed edges and at most three additional sites suffice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {V F : Set (Fin m)} {i j p q x y z : Fin m} {u : Bool}
    {M : Mat2 K} {a b : K} {R : Fin m → Fin m → Prop}

def Match (W : Cells m K) (i j p q x y : Fin m) :=
  Orbit W i j x y ∨ Orbit W p q x y

def arrow (W : Cells m K) (i j p q x y : Fin m) :=
  W x y = W i j ∨ W x y = W p q

def Triangle (R : Fin m → Fin m → Prop) (x y z : Fin m) :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ R x y ∧ R y z ∧ R z x

def Acyclic (V : Set (Fin m)) (R : Fin m → Fin m → Prop) :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ¬Triangle R x y z

structure Criteria (W : Cells m K) (V : Set (Fin m)) (i j p q : Fin m) : Prop where
  spec : Spec W i j p q
  pairs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Match W i j p q x y
  first : Acyclic V (arrow W i j p q)
  second : Acyclic V (arrow W j i p q)

def Embedded (W : Cells m K) (V F : Set (Fin m)) :=
  F ⊆ V ∧ ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬Kin W V i j

def Keeps (W Z : Cells m K) (F : Set (Fin m)) :=
  ∀ i ∈ F, ∀ j ∈ F, ∀ p ∈ F, ∀ q ∈ F, Retain W Z i j p q

omit [Field K] in
theorem Match.flip (h : Match W i j p q x y) : Match W j i p q x y :=
  h.imp Orbit.flip id

theorem Seeds.total (h : Seeds W i j p q) (hs : Spec W i j p q)
    (he : Match W i j p q x y) :
    arrow W i j p q x y ↔ ¬arrow W i j p q y x := by
  have h₁ : W j i ≠ W i j := (h.distinct hs).symm
  have h₂ : W j i ≠ W p q := fun e => h.flip.left (e.symm ▸ h.scalar.1)
  have h₃ : W q p ≠ W i j := fun e => h.left (e ▸ h.scalar.2)
  have h₄ : W q p ≠ W p q := fun e => h.unequal (congrArg diag e.symm)
  rcases he with (hh|hh)|(hh|hh) <;> simp [arrow,hh.1,hh.2,h₁,h₂,h₃,h₄]

theorem BothColors.match_of (h : BothColors W V) (hi : i ∈ V) (hj : j ∈ V)
    (hp : p ∈ V) (hq : q ∈ V) (ha : Outer W V true i j) (hb : Outer W V false p q)
    (hx : x ∈ V) (hy : y ∈ V) (hn : ¬Kin W V x y) : Match W i j p q x y := by
  by_cases hc : Color W true x y
  · exact .inl (h.orbit hi hj hx hy ha ⟨hc,hn⟩)
  · exact .inr (h.orbit hp hq hx hy hb ⟨h.cross hx hy hn hc,hn⟩)

theorem BothColors.acyclic (h : BothColors W V) (hf : Embedded W V F)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (ha : Outer W V true i j) (hb : Outer W V false p q)
    (hs : Spec W i j p q) : Acyclic F (arrow W i j p q) := by
  have hm : Seeds W i j p q := ⟨ha.1,hb.1,h.proper _ hi _ hj,h.proper _ hp _ hq⟩
  have hd : Directed W V (arrow W i j p q) := by
    refine ⟨fun _ hx _ hy hn => hm.total hs (h.match_of hi hj hp hq ha hb hx hy hn),?_⟩
    intro x y z he
    simp only [arrow,he.1,he.2,and_self,iff_self]
  rintro x hx y hy z hz ⟨e₁,e₂,e₃,he⟩
  exact hd.noCircuit h (hf.1 hx) (hf.1 hy) (hf.1 hz)
    (hf.2 _ hx _ hy e₁) (hf.2 _ hy _ hz e₂) (hf.2 _ hz _ hx e₃) (.inl he)

theorem BothColors.criteria (h : BothColors W V) (hf : Embedded W V F)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (ha : Outer W V true i j) (hb : Outer W V false p q)
    (hs : Spec W i j p q) : Criteria W F i j p q := by
  have hm : Seeds W i j p q := ⟨ha.1,hb.1,h.proper _ hi _ hj,h.proper _ hp _ hq⟩
  exact ⟨hs,fun _ hx _ hy e =>
    h.match_of hi hj hp hq ha hb (hf.1 hx) (hf.1 hy) (hf.2 _ hx _ hy e),
    h.acyclic hf hi hj hp hq ha hb hs,
    h.acyclic hf hj hi hp hq ha.rev hb (hm.reverse hs)⟩

end Rank2.Internal.Star
