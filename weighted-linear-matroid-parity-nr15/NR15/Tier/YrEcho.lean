import NR15.Tier.YqEcho
/-! Retain the observed entry at each active region after normalization. -/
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
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

open NR15.Tier.Track
variable {avoid : Set I}

def SavedEcho (Δ avoid : Set I) (σ : Session F I) (o : ℕ) (r : Bool) (c : Upper I) (ρ : I → I)
    (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q R B H, Refined r c ρ π p s Q R B H ∧
    Kept (EchoingWithin Δ avoid (WrittenAt σ)) r o c ρ π p s R B ∧
    ∀ z, baked H B z = (innerBlock c.full K).C (A₀ z)

theorem SavedEcho.real {idx : ℕ} (a : Spin.Taped (EchoingZero Δ (WrittenAt σ)) r idx α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (v : α.uniform s) (m : Legal p s (innerBlock α K)) :
    SavedEcho Δ avoid σ idx r (.real α) ρ π p s A₀ K := by
  obtain ⟨Q,C₀,t,e⟩ := a.resave (avoid:=avoid) o v m
  have d : baked (Contacts.emptyForm (F:=F) (I:=I)) C₀ = C₀ := by
    ext z
    rw [baked_apply,Contacts.empty]
  refine ⟨Q,Q,C₀,Contacts.emptyForm (F:=F) (I:=I),⟨.real t.clean,.zero _ _ _,t.clean.built.good,?_,rfl⟩,.real t,?_⟩
  · rw [d];exact .real t.clean.built
  rw [d];exact e

theorem SavedEcho.cut {idx : ℕ} (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1)
    (m : Legal p s (innerBlock (.stretchBy l α) K)) :
    SavedEcho Δ avoid σ idx r (.cut l α) ρ π p s (LinearEquiv.refl F D) K := by
  let U := innerBlock (.stretchBy l α) K
  have e : Residue (.cut l α) π s U := by
    refine ⟨inner_fine m (fun i h => ⟨(v i h).symm,rfl⟩),?_⟩
    intro i k a
    by_contra h
    exact a ((inner_at _ _).trans (ite_eq_right h))
  have f := leaf_exposed (F:=F) (p:=p) (j:=j) (L:=α.zone) o
  have b := f.corrected m.zero_slack
  refine ⟨_,_,.refl _ _,U,
    ⟨.cut pos pin names v o,e,⟨⟨b.empty,b.bound,rfl⟩,?_⟩,?_,?_⟩,.cut pos pin names v o,fun _ => rfl⟩
  · rintro _ _ _ _ ⟨_,_,g,rfl,_⟩
    exact (leaf_place pin g).contract U
  · exact (Reads.cut (F:=F) (l:=l) pin names v).trans (pairing U) _
  exact b.span.trans f.span.symm

/-! Normalizing a physical reversal preserves the actual postorder fields. -/
theorem SavedEcho.merge (a : SavedEcho Δ avoid σ o r c ρ π p s A₀ K)
    (b : SavedEcho Δ avoid σ (o+c.nodes) r d₀ ρ π p s C₀ K) (d : Disjoint c.zone d₀.zone) :
    SavedEcho Δ avoid σ o r (.merge c d₀) ρ π p s (A₀.trans C₀) K := by
  obtain ⟨_,_,_,_,g,t,h⟩ := a
  obtain ⟨_,_,_,_,u,t',v⟩ := b
  refine ⟨_,_,_,_,g.join u d,.merge t t' d,?_⟩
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

theorem Taped.resave {start : ℕ} (g : Taped (EchoingZero Δ (WrittenAt σ)) r start c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : c.uniform s) (legal : Legal p s (innerBlock c.full K)) :
    c.hidden ⊆ avoid → SavedEcho Δ avoid σ start r c ρ π p s A₀ K := by
  intro cover
  induction g generalizing K with
  | real h => exact SavedEcho.real h o a legal
  | cut d e f u _ => exact SavedEcho.cut d e f u o legal
  | @merge idx c d₀ _ _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [uniform] at a
    exact (ih o a.1 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inl h) legal) (Set.Subset.trans Set.subset_union_left cover)).merge
      (ik o a.2 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inr h) legal) (Set.Subset.trans Set.subset_union_right cover)) d
  | @raise idx c ρ π p s P₀ A₀ l j v h A g pos u y leg off small range valid entry ih =>
    let B := innerBlock (.stretchBy l c.full) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((legal.back pos.le).undo y)
    obtain ⟨Q,Q',C₀,H,f,tape,z⟩ := ih o a (inner_legal _ m) cover
    have w : ∀ i ∉ c.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ c.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have t := f.together g.built.reads o pos y (outer_legal _ m) legal (valid _ pos) e
    have u₀ (m' : ℤ) (d : 0 < m') :=
      installed_valid o (outer_legal _ m) y f.tree.build.good.sound
        (show (generatedBy Q').map (peak p (outerBlock c.full U) j v) = _ by rw [← f.span];exact t) d
    refine ⟨_,_,_,_,f.raise (h:=h) o pos u y (outer_legal _ m)
      (fun _ v => outer_out (v₀ _ v)) (out_zero _ _) small range t,
        .raise tape pos u y (outer_legal _ m) (fun _ v => outer_out (v₀ _ v))
          (out_zero _ _) small range u₀ ⟨entry.1.other,?_⟩,e⟩
    exact entry.2.visible legal cover f.residue e
  | adjust _ z e ih =>
    obtain ⟨_,_,_,_,h,tape,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.1.symm))
      (inner_fine legal (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.1.symm⟩)) cover
    exact ⟨_,_,_,_,h.adjust z e,.adjust tape z e,f⟩

/-! Displayed contact and inverse from the same recorded postorder. -/
theorem Taped.redisplay (a : Taped (EchoingZero Δ (WrittenAt σ)) true 0 c ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (g : c.uniform s) (m : Legal p s K)
    (sh : σ.Shows c.nodes A₀) (cover : c.hidden ⊆ avoid) :
    ∃ P₁ B A H, Display true c ρ π p s P₁ B A ∧ Residue c π s H ∧
      forestForm K A₀ = H.plus (forestForm A B) ∧
      (∀ x, A.C (B (H.C x)) = K.C (A₀ x)) ∧
      Kept (EchoingWithin Δ avoid (WrittenAt σ)) true 0 c ρ π p s P₁ B ∧ σ.Shows c.nodes B := by
  obtain ⟨_,Q,B,H,h,tape,f⟩ := a.resave o g (inner_legal _ m) cover
  have e (x) : (outerBlock c.full K).C (B (H.C x)) = K.C (A₀ x) := by
    rw [← baked_apply,f,← Form.combine,partition_block]
  refine ⟨Q,B,outerBlock c.full K,H,⟨h.tree,outer_legal _ m,out_zero _ _⟩,h.residue,?_,e,tape,?_⟩
  · apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ a.built.operator a.built.confined.one,Form.combine,
      ← forestForm_vac _ h.tree.build.operator h.tree.build.confined.one,e]
  obtain ⟨M,z,d⟩ := sh
  refine ⟨M,z.trans ?_,d⟩
  apply LinearMap.ext
  intro t
  have k := f (gen F t)
  rw [baked_apply,H.atom,unit_gen a.built.operator a.built.confined.one,Form.atom] at k
  change (vac (A₀ 1))⁻¹ • firstVec (A₀ (gen F t)) =
    (vac (B 1))⁻¹ • firstVec (B (gen F t))
  rw [h.tree.build.confined.one,a.built.confined.one,k,unit_gen a.built.operator a.built.confined.one]
end Upper
end NR53.Wedge.Spin.Deferred
