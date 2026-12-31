import NR53.ReachTraverse
import NR53.ReachClean

/-! The root principal pivot of the forest produced by the adaptive traversal. -/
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
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

section

set_option maxHeartbeats 1300000 in
omit [DecidableEq F] in
theorem Shifted.exchange (f : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X) (c : Built r α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ α.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) :
    ∃ H, Exchange α π p s P₀ A₀ A w b x Z W q P₁ A₁ H := by
  obtain ⟨_,t⟩ := root_tight (c.good.sound.bound h₀).1 leg a v
  let M := rootStage A B X W
  have k : vac (M 1) = vac (A.C (term F W.reverse * x)) := by
    change vac (A.C (rewind B (X++W) 1)) = _
    rw [f.step.extendUnit m u]
  have r (z : D) : vac (A.C (A₀ ((toggle F (Z++W)).symm z))) =
      vac ((form M).C (A₁ z)) * vac (A.C (term F W.reverse * x)) := by
    rw [f.link.extendOrder u,← k]
    exact vac_factor (rootStage_spin A f.step.spin _ _) (k.trans_ne v) (A₁ z)
  have n := append_outside f.link.subset f.link.nodup m u
  have r₀ (z : D) : vac ((forestForm A A₀).C ((toggle F (Z++W)).symm z)) =
      vac ((forestForm (form M) A₁).C z) * vac (A.C (term F W.reverse * x)) := by
    rw [← forestForm_vac A c.operator f.link.old.one,← forestForm_vac (form M)
      f.build.operator f.link.fresh.one,r]
  obtain ⟨g,h⟩ := scalar_principal n v r₀
  refine ⟨form M,⟨⟨B,E,X,f,rfl⟩,.adjust f.build (odd_twist _ o) ?_,
    (f.root_filter leg m u a t).input,n,g,h,r⟩⟩
  intro i e
  have b : i ∉ W := fun l => u i l e
  exact ⟨twist_old b,by simp [twist,b],twist_old b⟩

theorem Taped.exchange (c : Taped (ReadyAt σ Δ) r 0 α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ α.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ α.zone A₀ x)
    (start : σ.Start Δ 0 α.zone π) :
    ∃ Z q P₁ A₁ H, Exchange α π p s P₀ A₀ A w b x Z W q P₁ A₁ H ∧
      Taped (WrittenAt σ) true 0 α (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁ ∧
      σ.Balanced 0 α.nodes α.zone q ∧ σ.Shows α.nodes A₁ := by
  have d := (root_tight (c.built.good.sound.bound h₀).1 leg a v).1
  have pre : Prior σ 0 α.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ.first⟩
  obtain ⟨Z,q,P₁,A₁,B,E,X,f,tape,buf,showing⟩ := c.traverse o h₀ d ch start pre
  obtain ⟨H,b⟩ := f.exchange c.built o leg m u h₀ a v
  rw [zero_add] at buf showing
  refine ⟨Z,q,P₁,A₁,H,b,.adjust tape (odd_twist _ o) ?_,buf,showing⟩
  intro i e
  have h : i ∉ W := fun l => u i l e
  exact ⟨twist_old h,by simp [twist,h],twist_old h⟩

end

/-! The cleaned result of a taped exchange has the same matrix, addresses, vectors and cumulative inverse. -/
def Saved (σ : Session F I) (α : Structure I) (π p s : I → ℤ) (M : Matrix I I F) :=
  ∃ P₀ A₀ A, Displayed α π p s P₀ A₀ A ∧ physical (forestForm A A₀) = M ∧
    Kept (WrittenAt σ) true 0 α π p s P₀ A₀ ∧
    σ.Shows α.nodes A₀ ∧ ∀ i ∈ α.zone, σ.charge α.nodes i = p i

theorem Saved.dictionary {M : Matrix I I F} (c : Saved σ α π p s M) :
    Dictionary α π p s M := by
  obtain ⟨P₀,A₀,A,x,e,_⟩ := c
  exact ⟨P₀,A₀,A,x,e⟩

theorem Taped.display (c : Taped (WrittenAt σ) true 0 α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (a : α.uniform s) (m : Legal p s K)
    (sh : σ.Shows α.nodes A₀) (pr : ∀ i ∈ α.zone, σ.charge α.nodes i = p i) :
    Saved σ α π p s (physical (forestForm K A₀)) := by
  obtain ⟨Q,C₀,h,v⟩ := c.save odd a (inner_legal α m)
  have e (x) : (outerBlock α K).C (C₀ x) = K.C (A₀ x) := by
    rw [v,← Form.combine,partition_block]
  refine ⟨Q,C₀,outerBlock α K,⟨h.clean,outer_legal _ m,out_zero _ _⟩,?_,h,?_,pr⟩
  · apply congrArg physical
    apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ h.clean.built.operator h.clean.built.confined.one,
      ← forestForm_vac _ c.built.operator c.built.confined.one,e]
  · obtain ⟨M,z,d⟩ := sh
    refine ⟨M,z.trans ?_,d⟩
    apply LinearMap.ext
    intro x
    change (vac (A₀ 1))⁻¹ • firstVec (A₀ (gen F x)) =
      (vac (C₀ 1))⁻¹ • firstVec (C₀ (gen F x))
    rw [h.clean.built.confined.one,c.built.confined.one,v,c.built.axis,Form.atom]

def Revision (σ : Session F I) (α : Structure I) (π p s : I → ℤ)
    (M : Matrix I I F) (Z W : List I) :=
  ∃ u, Saved σ α (twist (Z++W) π) u (twist (Z++W) s) M ∧
    (∀ i ∉ α.zone, u i = twist W p i) ∧ ∑ i, u i = ∑ i, p i

/-! Combine the actual postorder result with the physical principal pivot in any supplied ordering of the leaves. -/
theorem Exchange.saved (c : Exchange α π p s P₀ A₀ A w b x Z W q P₁ A₁ H)
    (o : ∀ i, s i % 2 = 1) (a : α.uniform s) (n : W.Nodup) (g : ∀ i ∈ W, i ∉ α.zone)
    (d : w+weight p W = 0) (v : Z.Perm Y)
    (tape : Taped (WrittenAt σ) true 0 α (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁)
    (buf : σ.Balanced 0 α.nodes α.zone q) (sh : σ.Shows α.nodes A₁) :
    Revision σ α π p s (physical (forestForm H A₁)) Y W := by
  obtain ⟨_,_,_,f,_⟩ := c.shifted
  have t := (a.change f.pairs).congr (t:=twist (Z++W) s)
    (fun i l => twist_old (fun k => g i k l))
  have y := v.append_right W
  unfold Revision
  rw [← reorder_price y π,← reorder_price y s]
  refine ⟨twist W q,tape.display (odd_twist _ o) t c.legal sh ?_,?_,f.total n g d⟩
  · intro i h
    rw [buf.prices i h,twist,ite_eq_right (fun l => g i l h)]
  intro i h
  simp [twist,f.zone i h]

set_option maxHeartbeats 1200000 in
theorem Taped.refit (a₀ : Taped (ReadyAt σ Δ) r 0 α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (leg : Legal p s A)
    (m : α.Closed Z) (n : Z.Nodup) (v : ∀ i ∈ Z, i ∈ α.zone)
    (b : W.Nodup) (g : ∀ i ∈ W, i ∉ α.zone) (k : weight π Z + weight p W = 0)
    (sel : Exactly Δ α.zone Z) (init : σ.Start Δ 0 α.zone π)
    (d : Regular (corner (physical (forestForm A A₀)) (Z++W))) :
    ∃ Dᵦ, Principal (Z++W) (physical (forestForm A A₀)) Dᵦ ∧ Revision σ α π p s Dᵦ Z W := by
  have c := a₀.built
  obtain ⟨X,h,u⟩ := c.ordered m n v
  have l := regular_reorder (K:=forestForm A A₀) d (append_outside v n b g)
    (u.symm.append_right W)
  have e := assembled_regular c (c.distinct h) b g h.belongs l
  obtain ⟨_,f⟩ := (c.reads _ _ _).mpr ⟨X,h,reorder_cost u π,rfl,rfl⟩
  obtain ⟨Y,q,P₁,A₁,H,w,tape,buf,sh⟩ := a₀.exchange o leg b g f k e
    ⟨X,c.distinct h,(fun i => u.mem_iff.trans (sel i)),rfl⟩ init
  obtain ⟨_,_,_,z,_⟩ := w.shifted
  have y : Y.Perm Z := (z.selected (c.distinct h) rfl).trans u
  have r₀ := w.pivoted.reorder ((forestForm A A₀).table_alt _) w.nodup w.regular
    (y.append_right W)
  exact ⟨_,r₀.2,w.saved o a b g k y tape buf sh⟩

end Spin

end NR53.Wedge
