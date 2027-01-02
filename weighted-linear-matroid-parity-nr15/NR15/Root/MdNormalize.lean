import NR53.WideLabUpperTapeInside

/-! Self-contact separation in an exposed upper dictionary. -/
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
def Presented (r : Bool) (c : Upper I) (ρ : I → I)
    (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q R B H, Refined r c ρ π p s Q R B H ∧
    ∀ z, baked H B z = (innerBlock c.full K).C (A₀ z)

theorem Presented.real (a : Built r α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (v : α.uniform s) (m : Legal p s (innerBlock α K)) :
    Presented r (.real α) ρ π p s A₀ K := by
  obtain ⟨Q,C₀,t,e⟩ := a.clean o v m
  have d : baked (Contacts.emptyForm (F:=F) (I:=I)) C₀ = C₀ := by
    ext z
    rw [baked_apply,Contacts.empty]
  refine ⟨Q,Q,C₀,Contacts.emptyForm (F:=F) (I:=I),⟨.real t,.zero _ _ _,t.built.good,?_,rfl⟩,?_⟩
  · rw [d];exact .real t.built
  rw [d];exact e

theorem Presented.cut (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1)
    (m : Legal p s (innerBlock (.stretchBy l α) K)) :
    Presented r (.cut l α) ρ π p s (LinearEquiv.refl F D) K := by
  let U := innerBlock (.stretchBy l α) K
  have e : Residue (.cut l α) π s U := by
    refine ⟨inner_fine m (fun i h => ⟨(v i h).symm,rfl⟩),?_⟩
    intro i k a
    by_contra h
    exact a ((inner_at _ _).trans (ite_eq_right h))
  have f := leaf_exposed (F:=F) (p:=p) (j:=j) (L:=α.zone) o
  have b := f.corrected m.zero_slack
  refine ⟨_,_,.refl _ _,U,
    ⟨.cut pos pin names v o,e,⟨⟨b.empty,b.bound,rfl⟩,?_⟩,?_,?_⟩,fun _ => rfl⟩
  · rintro _ _ _ _ ⟨_,_,g,rfl,_⟩
    exact (leaf_place pin g).contract U
  · exact (Reads.cut (F:=F) (l:=l) pin names v).trans (pairing U) _
  exact b.span.trans f.span.symm

/-! Normalizing a physical reversal preserves the actual postorder fields. -/
theorem Presented.merge (a : Presented r c ρ π p s A₀ K)
    (b : Presented r d₀ ρ π p s C₀ K) (d : Disjoint c.zone d₀.zone) :
    Presented r (.merge c d₀) ρ π p s (A₀.trans C₀) K := by
  obtain ⟨_,_,_,_,g,h⟩ := a
  obtain ⟨_,_,_,_,u,v⟩ := b
  refine ⟨_,_,_,_,g.join u d,?_⟩
  intro z
  rw [meet g.tree.build.confined u.residue.confined d,full,inner_join d,Form.combine,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,h]
  have y : WithinAxes (pairing (innerBlock c.full K)) c.zone := by
    intro S e x m
    exact m.contract _
  have w := u.confined.commute d.symm y (inner_remote _ _) (A₀ z)
  rw [pairing_apply,pairing_apply,v] at w
  rw [← w,← Form.combine,← Form.combine]
  congr 2
  apply form_ext
  intro i j
  exact add_comm _ _

theorem Build.present (g : Build r c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : c.uniform s) (legal : Legal p s (innerBlock c.full K)) :
    Presented r c ρ π p s A₀ K := by
  induction g generalizing K with
  | real h => exact Presented.real h o a legal
  | cut d e f u _ => exact Presented.cut d e f u o legal
  | @merge c d₀ _ _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [uniform] at a
    exact (ih o a.1 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inl h) legal)).merge
      (ik o a.2 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inr h) legal)) d
  | @raise c ρ π p s P₀ A₀ l j v h A g pos u y leg off small range valid ih =>
    let B := innerBlock (.stretchBy l c.full) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((legal.back pos.le).undo y)
    obtain ⟨Q,Q',C₀,H,f,z⟩ := ih o a (inner_legal _ m)
    have w : ∀ i ∉ c.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ c.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have t := f.together g.reads o pos y (outer_legal _ m) legal (valid _ pos) e
    exact ⟨_,_,_,_,f.raise (h:=h) o pos u y (outer_legal _ m)
      (fun _ v => outer_out (v₀ _ v)) (out_zero _ _) small range t,e⟩
  | adjust _ z e ih =>
    obtain ⟨_,_,_,_,h,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.1.symm))
      (inner_fine legal (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.1.symm⟩))
    exact ⟨_,_,_,_,h.adjust z e,f⟩

/-! Displayed contact and inverse from the same recorded postorder. -/
theorem Build.display (a : Build true c ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (g : c.uniform s) (m : Legal p s K) :
    ∃ P₁ B A H, Display true c ρ π p s P₁ B A ∧ Residue c π s H ∧
      forestForm K A₀ = H.plus (forestForm A B) ∧
      (∀ x, A.C (B (H.C x)) = K.C (A₀ x)) := by
  obtain ⟨_,Q,B,H,h,f⟩ := a.present o g (inner_legal _ m)
  have e (x) : (outerBlock c.full K).C (B (H.C x)) = K.C (A₀ x) := by
    rw [← baked_apply,f,← Form.combine,partition_block]
  refine ⟨Q,B,outerBlock c.full K,H,⟨h.tree,outer_legal _ m,out_zero _ _⟩,h.residue,?_,e⟩
  · apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ a.operator a.confined.one,Form.combine,
      ← forestForm_vac _ h.tree.build.operator h.tree.build.confined.one,e]

end Upper
end NR53.Wedge.Spin.Deferred
