import NR53.SwapChoose
import NR53.SwapJoint

/-! The full operator identity before and after reversal, valid on arbitrary inputs and on the same raw support as the leading transfer. -/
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

section

omit [Fintype I] in
theorem Confined.more (g : Confined B L) (u : L ⊆ J) : Confined B J :=
  ⟨g.inside.more u,g.remote.more u,fun d => g.commute (d.mono_left u),g.one⟩

omit [Fintype I] in
theorem Confined.thenOp (g : Confined B L) (f : Confined R L) : Confined (B.trans R) L := by
  refine ⟨g.inside.chain f.inside,g.remote.chain f.remote,?_,?_⟩
  · intro J E u v w z
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,f.commute u v w,g.commute u v w]
  · rw [LinearEquiv.trans_apply,g.one,f.one]

omit [Fintype I] in
theorem Confined.join (g : Confined B L) (f : Confined R J) : Confined (B.trans R) (L ∪ J) :=
  (g.more Set.subset_union_left).thenOp (f.more Set.subset_union_right)

omit [Fintype I] in
theorem confined_id (F : Type) [Field F] (L : Set I) :
    Confined (LinearEquiv.refl F (Ext F (I → F))) L :=
  ⟨by intro S e x h;exact h,fun _ _ _ => rfl,fun _ _ _ _ => rfl,rfl⟩

structure Link (L : Set I) (A₀ A₁ B : Op) (Z X : List I) : Prop where
  old : Confined A₀ L
  fresh : Confined A₁ L
  subset : ∀ i ∈ Z, i ∈ L
  nodup : Z.Nodup
  equation : ∀ z, A₀ ((toggle F Z).symm z) = rewind B X (A₁ z)

theorem BlockStep.rewind_stays (v : BlockStep L p s q t B E X w b x) :
    WithinAxes (rewind B X) L :=
  v.frame.support.chain (WithinAxes.turning v.belongs).back

theorem Link.join (u : Link L A₀ A₁ B Z X) (g : Link J C₀ C₁ R Z' Y)
    (a : BlockStep L p s q t B E X w b x) (r : BlockStep J p s q t R G Y w' b' y)
    (d : Disjoint L J) :
    Link (L ∪ J) (A₀.trans C₀) (A₁.trans C₁) (B.trans R) (Z++Z') (X++Y) := by
  refine ⟨u.old.join g.old,u.fresh.join g.fresh,
    fun i h => (List.mem_append.mp h).imp (u.subset i) (g.subset i),
    List.nodup_append.mpr ⟨u.nodup,g.nodup,?_⟩,?_⟩
  · intro i h j k e
    subst j
    exact Set.disjoint_left.mp d (u.subset i h) (g.subset i k)
  intro z
  have v (i) (h : i ∈ X) := Set.disjoint_left.mp d (a.belongs i h)
  have e (i) (h : i ∈ Z'.reverse) : i ∉ L :=
    Set.disjoint_left.mp d.symm (g.subset i (List.mem_reverse.mp h))
  rw [LinearEquiv.trans_apply,inverse,List.reverse_append,append,
    away_toggle u.old.remote u.old.inside e,← inverse,← inverse,
    u.equation,g.equation,rewind_join r.frame.remote r.frame.support v,
    LinearEquiv.trans_apply,g.fresh.commute d.symm a.rewind_stays a.rewind_remote]

end

/-! The residual equation for one parent cancels all boundary flips, including the signs on a single incoming axis. -/
section
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}

section

theorem Link.parent (u : Link L A₀ A₁ B Z X)
    (d : LocalStep.Rebuilt A v h B X Y p s q t k a l δ R L P₁)
    (old : Confined (liftAt A j v h) L) :
    Link L (A₀.trans (liftAt A j v h))
      (A₁.trans (liftAt (form (reform A v h B X Y)) a δ d.normalized.pin)) R Z Y := by
  refine ⟨u.old.thenOp old,u.fresh.thenOp (isolated d.pin d.contacts d.supported),
    u.subset,u.nodup,?_⟩
  intro z
  have r := d.normalized.exact (A₁ z)
  rw [LinearEquiv.trans_apply,u.equation]
  change single j v A (rewind B X (A₁ z)) =
    (toggle F Y).symm (R (single a δ (form (reform A v h B X Y)) (A₁ z)))
  rw [← r]
  exact ((toggle F Y).symm_apply_apply _).symm

omit [Fintype I] in
theorem Link.id (L : Set I) (X : List I)
    (s : ∀ i ∈ X, i ∈ L) (n : X.Nodup) :
    Link L (LinearEquiv.refl F D) (LinearEquiv.refl F D) (LinearEquiv.refl F D) X X :=
  ⟨confined_id F _,confined_id F _,s,n,fun _ => rfl⟩

theorem Link.raw (u : Link L A₀ A₁ B Z X) (c : BlockStep L p s q t B E X w b x) :
    A₀ ((toggle F Z).symm 1) = x := by rw [u.equation,u.fresh.one,c.unit]

end

/-! Exposed products of disjoint components. Only local response spaces enter the induction. -/
section
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}

section

def generatedBy (P₀ : FamilyOut F I) := Submodule.span F (tightSet P₀)

def combine (P₀ P₁ : FamilyOut F I) : FamilyOut F I := fun w b x y =>
  ∃ w₀ b₀ w₁ b₁ : ℤ, ∃ x₀ y₀ x₁ y₁ : D, P₀ w₀ b₀ x₀ y₀ ∧ P₁ w₁ b₁ x₁ y₁ ∧
    w = w₀+w₁ ∧ b = b₀+b₁ ∧ x = x₀*x₁ ∧ y = y₀*y₁

omit [Fintype I] [DecidableEq I] in
theorem in_product (u : x ∈ generatedBy P₀) (v : y ∈ generatedBy P₁) :
    x*y ∈ generatedBy (combine P₀ P₁) := by
  unfold generatedBy at u v
  induction u using Submodule.span_induction with
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [add_mul];exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h
  | mem x h =>
    obtain ⟨r,b,z,e⟩ := h
    induction v using Submodule.span_induction with
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [mul_add];exact Submodule.add_mem _ h g
    | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h
    | mem y u =>
      obtain ⟨s,d,t,f⟩ := u
      exact Submodule.subset_span ⟨_,_,_,_,_,_,_,_,_,_,_,e,f,rfl,rfl,rfl,rfl⟩

structure ValidAt (L : Set I) (P₀ : FamilyOut F I) (p s : I → ℤ) : Prop where
  sound : Realizes p s P₀ (tightSet P₀)
  located : Located P₀ L

namespace ValidAt
variable (h₀ : ValidAt L P₀ p s)
include h₀

theorem stays (m : x ∈ generatedBy P₀) : OnAxes L x := by
  apply OnAxes.in_span m
  rintro y ⟨_,_,_,e⟩
  exact support_of_exposure (h₀.sound.bound e).1 (h₀.located e)

omit [Fintype I] in
theorem central (o : ∀ i, s i % 2 = 1) (m : x ∈ generatedBy P₀) (z : D) : z*x = x*z := by
  unfold generatedBy at m
  induction m using Submodule.span_induction with
  | zero => rw [zero_mul,mul_zero]
  | add _ _ _ _ h g => rw [mul_add,add_mul,h,g]
  | smul _ _ _ h => rw [smul_mul_assoc,mul_smul_comm,h]
  | mem x m =>
    obtain ⟨_,_,_,e⟩ := m
    obtain ⟨r,b⟩ := h₀.sound.bound e
    exact r.tight_weight.central o b z

theorem reassign (m : ∀ i ∈ L, p i = q i ∧ s i = t i) : ValidAt L P₀ q t := by
  refine ⟨⟨h₀.sound.empty,?_,rfl⟩,h₀.located⟩
  intro w b x y e
  obtain ⟨h,z⟩ := h₀.sound.bound e
  exact ⟨reset_outside h (h₀.located e) (fun i l => (m i l).1) (fun i l => (m i l).2),z⟩

omit [Fintype I] in
theorem both (h₁ : ValidAt J P₁ p s) : ValidAt (L ∪ J) (combine P₀ P₁) p s := by
  refine ⟨⟨⟨_,_,_,_,_,_,_,_,h₀.sound.empty,h₁.sound.empty,rfl,rfl,by simp,by simp⟩,
    ?_,rfl⟩,?_⟩
  · rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,f,g,rfl,rfl,rfl,rfl⟩
    obtain ⟨r,b⟩ := h₀.sound.bound f
    obtain ⟨v,d⟩ := h₁.sound.bound g
    exact ⟨r.product v,by omega⟩
  · rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,f,g,_,_,rfl,_⟩
    exact ((h₀.located f).more Set.subset_union_left).product
      ((h₁.located g).more Set.subset_union_right)

end ValidAt

end

/-! Unordered forests can be bracketed using binary disjoint products. A reversal preserves the exact bracketed leaves, branch supports and positive lengths. -/
section

inductive Structure (I : Type)
  | void
  | pair (j i : I)
  | merge (a b : Structure I)
  | stretchBy (l : ℤ) (a : Structure I)

def Structure.zone : Structure I → Set I
  | .void => ∅
  | .pair j i => {j,i}
  | .merge a b => a.zone ∪ b.zone
  | .stretchBy _ a => a.zone

variable {α β : Structure I} {r : Bool}

def neutral (F I : Type) [Field F] : FamilyOut F I :=
  fun w b x y => w = 0 ∧ b = 0 ∧ x = 1 ∧ y = 1

inductive Built (r : Bool) :
    Structure I → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | void {π p s : I → ℤ} : Built r .void π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {i j : I} {π p s : I → ℤ} (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k)
      (o : ∀ i, s i % 2 = 1) :
      Built r (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | merge {α β : Structure I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Built r α π p s P₀ A₀) (v : Built r β π p s P₁ A₁)
      (e : Disjoint α.zone β.zone) :
      Built r (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {α : Structure I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op} {l : ℤ} {j : I} {v : I → F} {h : v j = 1}
      {A : Form F (I → F)}
      (child : Built r α π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
      (small : ∀ i ∉ α.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
      Built r (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {α : Structure I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Built r α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
      Built r α π' q t P₀ A₀

theorem Built.good (u : Built r α π p s P₀ A₀) : ValidAt α.zone P₀ p s := by
  induction u with
  | void =>
    refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩;exact ⟨.nil,rfl⟩
    · rintro _ _ _ _ ⟨_,_,rfl,_⟩;exact .unit
  | @pair i j π p s ne _ o =>
    have h := leaf_exposed (F:=F) (p:=p) (j:=j) (L:={j,i}) o
    exact ⟨⟨h.empty,h.bound,rfl⟩,leaf_place (by simp)⟩
  | merge _ _ _ h k => exact h.both k
  | @raise α π p s P₀ A₀ l j v h A _ pos held _ _ off small allRange all m =>
    have f := all _ pos
    refine ⟨⟨f.empty,f.bound,rfl⟩,?_⟩
    rintro w b _ _ ⟨x,y,g,rfl,rfl⟩
    exact (isolated (h:=h) held off small).inside (Set.Subset.refl _) (m.located g)
  | adjust _ _ eq g => exact g.reassign (fun i h => (eq _ h).2)

end

end

end

end Spin

end NR53.Wedge
