import NR53.WideLabUpperLift
import NR53.ReachKeep

/-! The root pivot is the same pivot certified by the session. -/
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

set_option maxHeartbeats 1300000 in
theorem Flip.exchange (f : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X) (c₀ : Build r c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) :
    ∃ H, Exchange c ρ ρ' π p s P₀ A₀ A w b x Z W q P₁ A₁ H := by
  obtain ⟨_,t⟩ := root_tight (c₀.good.sound.bound h₀).1 leg a v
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
    rw [← forestForm_vac A c₀.operator f.link.old.one,← forestForm_vac (form M)
      f.build.operator f.link.fresh.one,r]
  obtain ⟨g,h⟩ := scalar_principal n v r₀
  refine ⟨form M,⟨⟨B,E,X,f,rfl⟩,.adjust f.build (odd_twist _ o) ?_,
    (f.root_filter leg m u a t).input,n,g,h,r⟩⟩
  intro i e
  have b : i ∉ W := fun l => u i l e
  exact ⟨twist_old b,by simp [twist,b],twist_old b,rfl⟩

theorem Taped.exchange {c₁ : Upper I} (c : Taped (ReadyAt σ Δ) r 0 c₁ ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c₁.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c₁.zone A₀ x)
    (start : σ.Start Δ 0 c₁.zone π) :
    ∃ ρ' Z q P₁ A₁ H, Exchange c₁ ρ ρ' π p s P₀ A₀ A w b x Z W q P₁ A₁ H ∧
      Taped (WrittenAt σ) true 0 c₁ ρ' (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁ ∧
      σ.Balanced 0 c₁.nodes c₁.zone q ∧ σ.Shows c₁.nodes A₁ := by
  have d := (root_tight (c.built.good.sound.bound h₀).1 leg a v).1
  have pre : Prior σ 0 c₁.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ.first⟩
  obtain ⟨ρ',Z,q,P₁,A₁,B,E,X,f,tape,buf,showing⟩ := c.traverse o h₀ d ch start pre
  obtain ⟨H,b⟩ := f.exchange c.built o leg m u h₀ a v
  rw [zero_add] at buf showing
  refine ⟨ρ',Z,q,P₁,A₁,H,b,.adjust tape (odd_twist _ o) ?_,buf,showing⟩
  intro i e
  have h : i ∉ W := fun l => u i l e
  exact ⟨twist_old h,by simp [twist,h],twist_old h,rfl⟩

/-! A normalized postorder entry carries its physical column. -/
section

inductive Kept (check : Check F I) (r : Bool) :
    ℕ → Upper I → (I → I) → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | real {o : ℕ} {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (u : Spin.Kept check r o α π p s P₀ A₀) :
      Kept check r o (.real α) ρ π p s P₀ A₀
  | cut {o : ℕ} {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {l : ℤ} {j : I}
      (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
      (v : ∀ i ∈ α.zone, π i = p i) (odd : ∀ i, s i % 2 = 1) :
      Kept check r o (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _)
  | merge {o : ℕ} {c d₀ : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Kept check r o c ρ π p s P₀ A₀) (v : Kept check r (o+c.nodes) d₀ ρ π p s P₁ A₁)
      (e : Disjoint c.zone d₀.zone) :
      Kept check r o (.merge c d₀) ρ π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {o : ℕ} {c : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      {l : ℤ} {j : I} {v : I → F} {h : v j = 1} {A : Form F (I → F)}
      (child : Kept check r o c ρ π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ c.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
      (cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0)
      (small : ∀ i ∉ c.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j c.zone))
      (entry : check (o+c.nodes) c.zone π p s l j v (A₀.trans (liftAt A j v h))) :
      Kept check r o (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {o : ℕ} {c : Upper I} {ρ ρ' : I → I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Kept check r o c ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
      Kept check r o c ρ' π' q t P₀ A₀

omit [DecidableEq F] in
theorem Kept.clean {check : Check F I} (e : Kept check r o c ρ π p s P₀ A₀) :
    Clean r c ρ π p s P₀ A₀ := by
  induction e with
  | real m => exact .real m.clean
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e v f g x _ y => exact .raise y a b c d e v f g x
  | adjust _ t g y => exact .adjust y t g

omit [DecidableEq F] in
theorem Kept.taped {check : Check F I} (e : Kept check r o c ρ π p s P₀ A₀) :
    Taped check r o c ρ π p s P₀ A₀ := by
  induction e with
  | real m => exact .real m.taped
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e _ f g x z y => exact .raise y a b c d e f g x z
  | adjust _ t g y => exact .adjust y t g

end

end Upper

end NR53.Wedge.Spin.Deferred
