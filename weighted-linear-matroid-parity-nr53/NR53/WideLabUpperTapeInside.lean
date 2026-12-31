import NR53.WideLabUpperKeep
import NR53.ReachClean
import NR53.RouteInside
import NR53.RouteSpan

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

def Recorded (σ : Session F I) (o : ℕ) (r : Bool) (c : Upper I) (ρ : I → I)
    (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q R B H, Refined r c ρ π p s Q R B H ∧
    Kept (WrittenAt σ) r o c ρ π p s R B ∧
    ∀ z, baked H B z = (innerBlock c.full K).C (A₀ z)

theorem Recorded.real {idx : ℕ} (a : Spin.Taped (WrittenAt σ) r idx α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (v : α.uniform s) (m : Legal p s (innerBlock α K)) :
    Recorded σ idx r (.real α) ρ π p s A₀ K := by
  obtain ⟨Q,C₀,t,e⟩ := a.save o v m
  have d : baked (Contacts.emptyForm (F:=F) (I:=I)) C₀ = C₀ := by
    ext z
    rw [baked_apply,Contacts.empty]
  refine ⟨Q,Q,C₀,Contacts.emptyForm (F:=F) (I:=I),⟨.real t.clean,.zero _ _ _,t.clean.built.good,?_,rfl⟩,.real t,?_⟩
  · rw [d];exact .real t.clean.built
  rw [d];exact e

theorem Recorded.cut {idx : ℕ} (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1)
    (m : Legal p s (innerBlock (.stretchBy l α) K)) :
    Recorded σ idx r (.cut l α) ρ π p s (LinearEquiv.refl F D) K := by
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
theorem Recorded.merge (a : Recorded σ o r c ρ π p s A₀ K)
    (b : Recorded σ (o+c.nodes) r d₀ ρ π p s C₀ K) (d : Disjoint c.zone d₀.zone) :
    Recorded σ o r (.merge c d₀) ρ π p s (A₀.trans C₀) K := by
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

theorem Taped.save {start : ℕ} (g : Taped (WrittenAt σ) r start c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : c.uniform s) (legal : Legal p s (innerBlock c.full K)) :
    Recorded σ start r c ρ π p s A₀ K := by
  induction g generalizing K with
  | real h => exact Recorded.real h o a legal
  | cut d e f u _ => exact Recorded.cut d e f u o legal
  | @merge idx c d₀ _ _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [uniform] at a
    exact (ih o a.1 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inl h) legal)).merge
      (ik o a.2 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inr h) legal)) d
  | @raise idx c ρ π p s P₀ A₀ l j v h A g pos u y leg off small range valid entry ih =>
    let B := innerBlock (.stretchBy l c.full) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((legal.back pos.le).undo y)
    obtain ⟨Q,Q',C₀,H,f,tape,z⟩ := ih o a (inner_legal _ m)
    have w : ∀ i ∉ c.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ c.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have t := f.together g.built.reads o pos y (outer_legal _ m) legal (valid _ pos) e
    have u₀ (m' : ℤ) (d : 0 < m') :=
      installed_valid o (outer_legal _ m) y f.tree.build.good.sound
        (show (generatedBy Q').map (peak p (outerBlock c.full U) j v) = _ by rw [← f.span];exact t) d
    exact ⟨_,_,_,_,f.raise (h:=h) o pos u y (outer_legal _ m)
      (fun _ v => outer_out (v₀ _ v)) (out_zero _ _) small range t,
        .raise tape pos u y (outer_legal _ m) (fun _ v => outer_out (v₀ _ v))
          (out_zero _ _) small range u₀ entry.other,e⟩
  | adjust _ z e ih =>
    obtain ⟨_,_,_,_,h,tape,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.1.symm))
      (inner_fine legal (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.1.symm⟩))
    exact ⟨_,_,_,_,h.adjust z e,.adjust tape z e,f⟩

/-! Displayed contact and inverse from the same recorded postorder. -/
theorem Taped.display (a : Taped (WrittenAt σ) true 0 c ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (g : c.uniform s) (m : Legal p s K)
    (sh : σ.Shows c.nodes A₀) :
    ∃ P₁ B A H, Display true c ρ π p s P₁ B A ∧ Residue c π s H ∧
      forestForm K A₀ = H.plus (forestForm A B) ∧
      (∀ x, A.C (B (H.C x)) = K.C (A₀ x)) ∧
      Kept (WrittenAt σ) true 0 c ρ π p s P₁ B ∧ σ.Shows c.nodes B := by
  obtain ⟨_,Q,B,H,h,tape,f⟩ := a.save o g (inner_legal _ m)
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

/-! A single physical upper reversal, including the residual inside each cut. -/
structure Installed (σ : Session F I) (c : Upper I) (ρ ρ' : I → I) (π p s : I → ℤ) (A₀ : Op)
    (A : Form F V) (w b : ℤ) (x : D) (Z W : List I) (q : I → ℤ)
    (P₁ : FamilyOut F I) (A₁ : Op) (C H : Form F V) : Prop where
  reversal : Reversal c ρ ρ' π p s A₀ A w b x Z W q P₁ A₁ C H
  saved : Kept (WrittenAt σ) true 0 c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁
  shown : σ.Shows c.nodes A₁
  balanced : σ.Balanced 0 c.nodes c.zone q
  outside : ∀ i ∉ c.zone, q i = twist W p i

set_option maxHeartbeats 900000 in
theorem Taped.reversed (c₀ : Taped (ReadyAt σ Δ) r 0 c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (g : c.uniform s) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c.zone A₀ x)
    (start : σ.Start Δ 0 c.zone π) :
    ∃ ρ' Z q P₁ A₁ C H, Installed σ c ρ ρ' π p s A₀ A w b x Z W q P₁ A₁ C H := by
  obtain ⟨ρ',Z,q,R₀,C₀,K,h,tape,buf,sh⟩ := c₀.exchange o leg m u h₀ a v ch start
  obtain ⟨B,E,X,f,_⟩ := h.shifted
  have g' : c.uniform (twist (Z++W) s) := by
    apply (g.turn f.changes).congr
    intro i e
    simp [twist,show i ∉ W from fun l => u i l e]
  obtain ⟨P₁,A₁,C,H,d,r,e,corr,tape',sh'⟩ := tape.display (odd_twist _ o) g' h.legal sh
  refine ⟨ρ',Z,twist W q,P₁,A₁,C,H,⟨d,r,f.changes,f.link.subset,fun {_} k => f.mask k,?_,
    f.price,f.balance,g',f.total m u a,h.nodup,h.regular,?_,?_⟩,tape',sh',⟨?_,buf.away⟩,?_⟩
  · have p := f.link.raw f.step
    rw [inverse,from_empty (List.nodup_reverse.mpr f.link.nodup)] at p
    exact p.symm
  · rw [← e]
    exact h.pivoted
  · intro z
    rw [corr,h.value]
  · intro i e
    simp [twist,show i ∉ W from fun a => u i a e,buf.prices i e]
  · intro i e
    simp [twist,f.zone i e]

/-! Restrictions of a visible physical matrix to the recorded intervals. -/
theorem Build.no_inner {c₁ : Upper I} (c : Build r c₁ ρ π p s P₀ A₀)
    (z : ∀ i k, c₁.full.together i k → A.val (Skew.axis F i) (Skew.axis F k) = 0)
    (i k : I) (m : c₁.full.together i k) :
    A.val (mat A₀ (Skew.axis F i)) (mat A₀ (Skew.axis F k)) = 0 := by
  induction c with
  | real d => exact d.no_inner z i k m
  | cut =>
    exact (confined_id _ _).vanish (fun i v j u => z i j ⟨v,u⟩)
      (Structure.member m).1 (Structure.member m).2
  | merge g h d a b =>
    rcases (show _ ∨ _ from m) with x|x
    · rw [g.confined.rest d h.confined (Structure.member x).1,
        g.confined.rest d h.confined (Structure.member x).2]
      exact a (fun _ _ t => z _ _ (.inl t)) x
    · rw [unit_mat g.operator g.confined.one,LinearMap.comp_apply,LinearMap.comp_apply,
        g.confined.axis (Set.disjoint_left.mp d.symm (Structure.member x).1),
        g.confined.axis (Set.disjoint_left.mp d.symm (Structure.member x).2)]
      exact b (fun _ _ t => z _ _ (.inr t)) x
  | raise g _ u _ _ off small _ _ _ =>
    exact (g.confined.thenOp (isolated u off small)).vanish
      (fun i v j u => z i j ⟨v,u⟩) (Structure.member m).1 (Structure.member m).2
  | adjust _ _ _ a => exact a z m

theorem Build.surface {c₁ : Upper I} (c : Build r c₁ ρ π p s P₀ A₀)
    (z : ∀ i k, c₁.full.together i k → A.val (axis F i) (axis F k) = 0) :
    FitsInside c₁.full A₀ (physical (forestForm A A₀)) := by
  intro i k h
  rw [forestForm,unit_form c.operator c.confined.one (by rw [pairing_apply,A.one]),form_pairing]
  change _ = (form A₀).val (axis F i) (axis F k) + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k))
  rw [c.no_inner z i k h,add_zero]
  rfl

theorem Build.down {Dₐ : Matrix I I F} {c₁ : Upper I} (m : FitsInside (.stretchBy l c₁.full) (A₀.trans (liftAt A j v h)) Dₐ)
    (c : Build r c₁ ρ π p s P₀ A₀)
    (z : ∀ i k, c₁.full.together i k → A.val (axis F i) (axis F k) = 0) :
    FitsInside c₁.full A₀ Dₐ := by
  intro i k e
  rw [← m i k (Structure.member e),unit_form c.operator c.confined.one
    (by simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,pairing_apply,A.one,map_one]),
    form_lift]
  change _ = (form A₀).val (axis F i) (axis F k) + A.val (mat A₀ (axis F i)) (mat A₀ (axis F k))
  rw [c.no_inner z i k e,add_zero]
  rfl

theorem Taped.span {κ : Archive F I} (g : Taped κ.Known r o c ρ π p s P₀ A₀) : κ.Span o (o+c.nodes) c.zone := by
  induction g with
  | real d => exact d.span
  | cut => exact .empty
  | merge _ _ d a b =>
    rw [nodes,← Nat.add_assoc]
    exact a.join b d
  | raise _ _ h _ _ _ _ _ _ e a =>
    rw [nodes,← Nat.add_assoc]
    exact a.next h e
  | adjust _ _ _ a => exact a

end Upper

end NR53.Wedge.Spin.Deferred
