import NR53.SwapFamily

/-! The equation on exposed subspaces composes even for residuals which introduce a nonconstant vacuum. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}

section

omit [Fintype I] [DecidableEq I] in
theorem combine_map (g : (generatedBy P₀).map B.toLinearMap = generatedBy Q₀)
    (f : (generatedBy P₁).map E.toLinearMap = generatedBy Q₁)
    (e : ∀ x ∈ generatedBy P₀, ∀ y ∈ generatedBy P₁, G (x*y) = B x * E y) :
    (generatedBy (combine P₀ P₁)).map G.toLinearMap = generatedBy (combine Q₀ Q₁) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨_,_,_,_,_,_,_,_,z,_,w,t,u,_,_,_,rfl⟩
    have a := Submodule.subset_span (R:=F) (s:=tightSet P₀) ⟨_,_,_,t⟩
    have b := Submodule.subset_span (R:=F) (s:=tightSet P₁) ⟨_,_,_,u⟩
    change G (z*w) ∈ generatedBy (combine Q₀ Q₁)
    rw [e _ a _ b]
    apply in_product
    · rw [← g];exact ⟨_,a,rfl⟩
    · rw [← f];exact ⟨_,b,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,_,_,_,_,_,_,_,z,_,w,t,u,_,_,_,rfl⟩
    have a := Submodule.subset_span (R:=F) (s:=tightSet Q₀) ⟨_,_,_,t⟩
    have b := Submodule.subset_span (R:=F) (s:=tightSet Q₁) ⟨_,_,_,u⟩
    change z ∈ generatedBy Q₀ at a
    change w ∈ generatedBy Q₁ at b
    rw [← g] at a
    rw [← f] at b
    obtain ⟨x,c,rfl⟩ := a
    obtain ⟨y,d,rfl⟩ := b
    exact ⟨_,in_product c d,e _ c _ d⟩

theorem BlockStep.pair_map (a : BlockStep L p s q t B E X w b x)
    (r : BlockStep J p s q t R G Y w' b' y) (d : Disjoint L J)
    (left : ValidAt L P₀ q t) (right : ValidAt J P₁ q t)
    (old : ValidAt L Q₀ p s) (odd : ∀ i, t i % 2 = 1)
    (f : (generatedBy P₀).map (rewind E X).toLinearMap = generatedBy Q₀)
    (g : (generatedBy P₁).map (rewind G Y).toLinearMap = generatedBy Q₁) :
    (generatedBy (combine P₀ P₁)).map (rewind (E.trans G) (X++Y)).toLinearMap =
      generatedBy (combine Q₀ Q₁) := by
  refine combine_map f g ?_
  intro z m u v
  have h : rewind E X z ∈ generatedBy Q₀ := by
    rw [← f]; exact ⟨z,m,rfl⟩
  have o : OnAxes Jᶜ (rewind E X z) := (old.stays h).more
    (fun _ s => Set.disjoint_left.mp d s)
  have l : OnAxes Lᶜ u := (right.stays v).more (fun _ s => Set.disjoint_left.mp d.symm s)
  rw [rewind_join r.frame.leading r.frame.stays (fun i h => Set.disjoint_left.mp d (a.belongs i h)),
    ← left.central odd m,a.rewind_lead.product l,← right.central odd v,
    r.rewind_lead.product o]

end

/-! A reversal produces the same underlying branch tree, with leaf data twisted on the actual selected legs. Layers not involved in the reversal are left untouched. -/
section
variable {α β : Structure I} {r : Bool}

section

def Structure.Closed : Structure I → List I → Prop
  | .void, _ => True
  | .pair j i, Z => (j ∈ Z ↔ i ∈ Z)
  | .merge α β, Z => α.Closed Z ∧ β.Closed Z
  | .stretchBy _ α, Z => α.Closed Z

omit [Fintype I] [DecidableEq I] in
theorem Structure.Closed.replace (d : α.Closed Z)
    (e : ∀ i ∈ α.zone, i ∈ Z ↔ i ∈ Z') : α.Closed Z' := by
  induction α with
  | void => trivial
  | pair j i =>
    exact (e j (by simp [zone])).symm.trans ((show j ∈ Z ↔ i ∈ Z from d).trans
      (e i (by simp [zone])))
  | merge α β u v =>
    rw [Closed] at d ⊢
    exact ⟨u d.1 (fun i g => e i (.inl g)),v d.2 (fun i g => e i (.inr g))⟩
  | stretchBy _ _ u => exact u d e

structure Shifted (α : Structure I) (π p s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op)
    (w b : ℤ) (x : D) (Z : List I) (q : I → ℤ) (P₁ : FamilyOut F I)
    (A₁ B E : Op) (X : List I) : Prop where
  build : Built true α (twist Z π) q (twist Z s) P₁ A₁
  zone : ∀ i ∉ α.zone, q i = p i
  step : BlockStep α.zone p s q (twist Z s) B E X w b x
  link : Link α.zone A₀ A₁ B Z X
  onto : (generatedBy P₁).map (rewind E X).toLinearMap = generatedBy P₀
  pairs : α.Closed Z
  price : weight π Z = w
  balance : weight s Z = b

def Reversible (α : Structure I) (π p s : I → ℤ) (P₀ : FamilyOut F I)
    (A₀ : Op) (w b : ℤ) (x : D) :=
  ∃ Z q P₁ A₁ B E X, Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X

omit [Fintype I] in
theorem odd_twist (Z : List I) (o : ∀ i, s i % 2 = 1) : ∀ i, twist Z s i % 2 = 1 := by
  intro i
  unfold twist
  have := o i
  split <;> omega

namespace Shifted
variable (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
include c

theorem away : AgreesAway q (twist Z s) p s α.zone := by
  intro i h
  exact ⟨c.zone i h,by simp [twist,show i ∉ Z from fun z => h (c.link.subset i z)]⟩

theorem retune (o' : ∀ i, s i % 2 = 1) (v : ∀ i ∈ α.zone, π i = π' i ∧ p i = p' i ∧ s i = s' i) :
    Reversible α π' p' s' P₀ A₀ w b x := by
  classical
  let q' := fun i => if i ∈ α.zone then q i else p' i
  have o (i) (h : i ∈ α.zone) :
      q i = q' i ∧ twist Z s i = twist Z s' i := by
    simp [q',h,twist,(v i h).2.2]
  refine ⟨Z,q',P₁,A₁,B,E,X,⟨.adjust c.build (odd_twist _ o') ?_,fun i h => by simp [q',h],
    c.step.congr (fun i h => (v i h).2) o,c.link,c.onto,c.pairs,
      (Rule.reweight Z π' π (fun i u => (v i (c.link.subset i u)).1.symm)).trans c.price,
      (Rule.reweight Z s' s (fun i u => (v i (c.link.subset i u)).2.2.symm)).trans c.balance⟩⟩
  intro i h
  exact ⟨by simp [twist,(v i h).1],o _ h⟩

end Shifted

end

/-! A disjoint sum of two reversible subtrees remains reversible with the same signed original leaf prices. The two new price maps are assembled on disjoint domains. -/
theorem both_reversible
    (a : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (c : Shifted β π p s Q₀ C₀ w' b' y Z' u Q₁ C₁ R G Y)
    (h : ValidAt α.zone P₀ p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, s i % 2 = 1) :
    Reversible (.merge α β) π p s (combine P₀ Q₀) (A₀.trans C₀) (w+w') (b+b') (x*y) := by
  classical
  let q₁ := fun i => if i ∈ α.zone then q i else u i
  have left (i) (e : i ∈ α.zone) : i ∉ Z' := fun v => Set.disjoint_left.mp m e (c.link.subset i v)
  have right (i) (e : i ∈ β.zone) : i ∉ Z := fun v => Set.disjoint_left.mp m (a.link.subset i v) e
  have e₁ (i) (e : i ∈ α.zone) : q i = q₁ i ∧ twist Z s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,e],twist_old (left i e)⟩
  have e₂ (i) (e : i ∈ β.zone) : u i = q₁ i ∧ twist Z' s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,show i ∉ α.zone from Set.disjoint_left.mp m.symm e],twist_other (right i e)⟩
  have b₀ := a.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₁
  have b₁ := c.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₂
  refine ⟨Z++Z',q₁,combine P₁ Q₁,A₁.trans C₁,B.trans R,E.trans G,X++Y,
    ⟨.merge (.adjust a.build (odd_twist _ o) ?_) (.adjust c.build (odd_twist _ o) ?_) m,
      ?_,b₀.join b₁ m,a.link.join c.link b₀ b₁ m,
      b₀.pair_map b₁ m (a.build.good.reassign e₁) (c.build.good.reassign e₂) h
        (odd_twist _ o) a.onto c.onto,?_,?_,?_⟩⟩
  · exact fun i g => ⟨twist_old (left i g),e₁ i g⟩
  · exact fun i g => ⟨twist_other (right i g),e₂ i g⟩
  · intro i e
    exact (ite_eq_right (show i ∉ α.zone from fun k => e (.inl k))).trans
      (c.zone i (fun k => e (.inr k)))
  · rw [Structure.Closed]
    exact ⟨a.pairs.replace (fun i e => by simp [left i e]),
      c.pairs.replace (fun i e => by simp [right i e])⟩
  · rw [BlockStep.append_cost,a.price,c.price]
  · rw [BlockStep.append_cost,a.balance,c.balance]

end

end Spin

end NR53.Wedge
