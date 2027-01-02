import NR53.WideLabUpperBake
import NR53.ReachMatrix
import NR53.WideLabUpperExchange

/-! D.2. Distinct cuts pay and normalize independently. Their contacts recombine by addition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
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
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}

theorem Refined.join (a : Refined r c ρ π p s P₀ P₁ B H)
    (b : Refined r d₀ ρ π p s Q₀ Q₁ E K) (d : Disjoint c.zone d₀.zone) :
    Refined r (.merge c d₀) ρ π p s (combine P₀ Q₀) (combine P₁ Q₁)
      (B.trans E) (H.plus K) := by
  refine ⟨.merge a.tree b.tree d,a.residue.join b.residue,a.sound.both b.sound,?_,
    combine_same a.span b.span⟩
  rw [meet a.tree.build.confined b.residue.confined d]
  exact a.reads.merge b.reads a.confined b.confined d

/-! D.2. A corrected input computes the old upper operator on the very same list of physical axes, including inputs with vanishing leading part. -/
theorem Reads.relation (a : Reads c ρ π s P₀ A₀) (b : Reads c ρ π s Q₀ C₀)
    (e : ∀ z, single j v H (C₀ z) = K.C (single j v A (A₀ z))) :
    Related Q₀ (transfer (installed P₀ p A j v) K.C T) (single j v H) := by
  intro w x
  constructor
  · rintro ⟨m,_,_,_,⟨z,y,c,rfl,_⟩,rfl,_⟩
    obtain ⟨X,h,g,t,rfl⟩ := (a _ _ _).mp ⟨y,c⟩
    exact ⟨_,⟨m,(b _ _ _).mpr ⟨X,h,g,t,rfl⟩⟩,e _⟩
  · rintro ⟨z,⟨m,y,c⟩,rfl⟩
    obtain ⟨X,h,g,t,rfl⟩ := (b _ _ _).mp ⟨y,c⟩
    obtain ⟨y,v⟩ := (a _ _ _).mpr ⟨X,h,g,t,rfl⟩
    exact ⟨m,_,_,_,⟨_,_,v,rfl,rfl⟩,(e _).symm,rfl⟩

theorem Refined.together (g : Refined r c ρ π p s Q₀ Q₁ B J₀)
    (a : Reads c ρ π s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (d : 0 < l) (u : Allowed p s j v)
    (t : Legal p s H) (m : Legal (stretch p j l) s K)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j c.zone))
    (e : ∀ z, single j v H (baked J₀ B z) = K.C (single j v A (A₀ z))) :
    (generatedBy Q₀).map (peak p H j v) = Submodule.span F (stars F j c.zone) :=
  earlier_span o t u d g.sound.sound (a.relation g.reads e) (f.corrected m.zero_slack)

/-! D.2. The two generated spaces remain equal at every positive length after the contact is removed from the virtual leaf. -/
theorem Refined.raise (g : Refined r c ρ π p s Q₀ Q₁ B J₀)
    (o : ∀ i, s i % 2 = 1) (d : 0 < l) (pin : j ∈ c.zone) (u : Allowed p s j v)
    (t : Legal p s H) (off : ∀ i ∉ c.zone, H.val (axis F i) = 0)
    (cross : ∀ i k, c.full.together i k → H.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ c.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
    (same : (generatedBy Q₀).map (peak p H j v) = Submodule.span F (stars F j c.zone)) :
    Refined r (.rise l c) ρ π (stretch p j l) s (installed Q₀ p H j v)
      (installed Q₁ p H j v) (B.trans (liftAt H j v h)) J₀ := by
  have a := installed_valid o t u g.sound.sound same d
  have b (m) (e : 0 < m) :=
    installed_valid o t u g.tree.build.good.sound (g.span ▸ same :
      (generatedBy Q₁).map (peak p H j v) = Submodule.span F (stars F j c.zone)) e
  refine ⟨.raise g.tree d pin u t off cross small range b,g.residue.rise,
    ⟨⟨a.empty,a.bound,rfl⟩,?_⟩,g.reads.raise (h:=h),a.span.trans (b _ d).span.symm⟩
  rintro _ _ _ _ ⟨_,_,e,rfl,_⟩
  exact (isolated (h:=h) pin off small).inside (Set.Subset.refl _) (g.sound.located e)

/-! D.2. Operations outside a cut fix its input. A table with zero self-contact fixes all words supported on that cut. -/
theorem stationary (m : OnAxes L x) (a : Confined B J) (f : Disjoint L J) : B x = x := by
  have e := m.more (show L ⊆ Jᶜ from fun _ t => Set.disjoint_left.mp f t)
  simpa [a.one] using a.remote.product e (1:D)

theorem fixed_inside (m : OnAxes L x) (e : ∀ i ∈ L, ∀ j ∈ L, K.val (axis F i) (axis F j) = 0) :
    K.C x = x := by
  have t : K.C x = Contacts.emptyForm.C x :=
    m.form_eq (B:=Contacts.emptyForm) (fun _ u _ v => e _ u _ v)
  exact t.trans (Contacts.empty _)

theorem internal.pair (g : c.internal i j) : OnAxes c.zone (basisElt F i * basisElt F j) := by
  rw [← mul_one (basisElt F j)]
  exact (OnAxes.unit.left g.members.2).left g.members.1

theorem internal.clear (g : c.internal i j) (h : Build r c ρ π p s P₀ A₀)
    (l : ∀ i k, c.zone i → c.zone k → K.val (axis F i) (axis F k) = 0) :
    K.C (A₀ (basisElt F i * basisElt F j)) = A₀ (basisElt F i * basisElt F j) :=
  fixed_inside (h.confined.inside (Set.Subset.refl _) g.pair) (fun i t k u => l i k t u)

/-! D.2. After lowering all contacts, neither the root nor any ancestor contributes an entry inside a virtual leaf. -/
set_option maxHeartbeats 1200000 in
theorem Clean.empty_contact (m : Clean r c ρ π p s P₀ A₀)
    (e : c.internal i k)
    (z : ∀ i j, c.full.together i j → K.val (axis F i) (axis F j) = 0) :
    vac (K.C (A₀ (basisElt F i * basisElt F k))) = 0 := by
  induction m generalizing K with
  | real => exact False.elim e
  | cut =>
    obtain ⟨h,d⟩ := e
    simp [basisElt,Form.two,z i k ⟨h,d⟩]
  | @merge c d₀ _ _ _ _ _ _ _ _ a b g ih ik =>
    rw [LinearEquiv.trans_apply]
    rcases (show c.internal i k ∨ d₀.internal i k from e) with h|h
    · rw [stationary (a.build.confined.inside (Set.Subset.refl _) h.pair) b.build.confined g]
      exact ih h (fun i j u => z i j (.inl u))
    rw [stationary h.pair a.build.confined g.symm]
    exact ik h (fun i j u => z i j (.inr u))
  | @raise c ρ π p s P₀ A₀ l j v h A u pos held allow legal off cross small range all ih =>
    have g := Clean.raise (h:=h) u pos held allow legal off cross small range all
    rw [e.clear g.build (fun i k v w => z i k ⟨v,w⟩)]
    change vac (push (rebase j v) (A.C (A₀ _))) = 0
    rw [vac_push]
    exact ih e cross
  | adjust _ _ _ a => exact a e z

theorem Clean.off (m : Clean r c ρ π p s P₀ A₀) (e : c.internal i k)
    (z : ∀ i j, c.full.together i j → K.val (axis F i) (axis F j) = 0) :
    (forestForm K A₀).val (axis F i) (axis F k) = 0 := by
  have f := m.empty_contact e z
  rw [forestForm_vac _ m.build.operator m.build.confined.one] at f
  simpa [basisElt,Form.two] using f

/-! D.2. The self-block extracted after a pivot is precisely the aggregate legal correction. Removing it leaves the normalized physical contact table. -/
structure Display (r : Bool) (c : Upper I) (ρ : I → I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) (A : Form F V) : Prop where
  clean : Clean r c ρ π p s P₀ A₀
  legal : Legal p s A
  cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0

theorem Display.off (v : Display r c ρ π p s P₀ A₀ A) (e : c.internal i k) :
    (forestForm A A₀).val (axis F i) (axis F k) = 0 :=
  v.clean.off e v.cross

/-! W.9. One exposed-pricing reversal, normalized while retaining both the touched physical axes and every self-contact inside a cut. -/
structure Reversal (c : Upper I) (ρ ρ' : I → I) (π p s : I → ℤ) (A₀ : Op)
    (A : Form F V) (w b : ℤ) (x : D) (Z W : List I) (q : I → ℤ)
    (P₁ : FamilyOut F I) (A₁ : Op) (C H : Form F V) : Prop where
  display : Display true c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁ C
  residue : Residue c (twist (Z++W) π) (twist (Z++W) s) H
  changes : c.Changed ρ ρ' Z
  subset : ∀ i ∈ Z, i ∈ c.zone
  mask : ∀ {Δ}, Chose Δ c.zone A₀ x → Exactly Δ c.zone Z
  raw : x = A₀ (term F Z.reverse)
  price : weight π Z = w
  balance : weight s Z = b
  uniform : c.uniform (twist (Z++W) s)
  total : ∑ i, q i = ∑ i, p i
  nodup : (Z++W).Nodup
  regular : Regular (corner (physical (forestForm A A₀)) (Z++W))
  pivoted : Principal (Z++W) (physical (forestForm A A₀))
    (physical (H.plus (forestForm C A₁)))
  value : ∀ z, vac (A.C (A₀ ((toggle F (Z++W)).symm z))) =
    vac (C.C (A₁ (H.C z))) * vac (A.C (term F W.reverse * x))

end Upper

end NR53.Wedge.Spin.Deferred
