import NR53.WideLabUpperBuild

/-! W.9. A reversal preserves the full exposed shape and its legal classes. Its mask uses both real axes and the two axes at each selected virtual leaf. -/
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

structure Flip (c : Upper I) (ρ ρ' : I → I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) (w b : ℤ) (x : D) (Z : List I) (q : I → ℤ)
    (P₁ : FamilyOut F I) (A₁ B E : Op) (X : List I) : Prop where
  build : Build true c ρ' (twist Z π) q (twist Z s) P₁ A₁
  zone : ∀ i ∉ c.zone, q i = p i
  step : BlockStep c.zone p s q (twist Z s) B E X w b x
  link : Link c.zone A₀ A₁ B Z X
  onto : (generatedBy P₁).map (rewind E X).toLinearMap = generatedBy P₀
  changes : c.Changed ρ ρ' Z
  price : weight π Z = w
  balance : weight s Z = b

theorem Flip.away (a : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X) :
    AgreesAway q (twist Z s) p s c.zone := by
  intro i h
  exact ⟨a.zone i h,by simp [twist,show i ∉ Z from fun z => h (a.link.subset i z)]⟩

/-! W.9. The root exchange preserves filtering after pivoting the visible and singleton words. -/
section
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}

theorem Flip.root_filter
    (g₀ : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (a : w+weight p W = 0) (d : b+weight s W = 0) :
    Filters (rootStage A B X W) (twist W q) (twist (Z++W) s) p s := by
  have r : Rule B E.toLinearMap c.zone (twist W q) (twist (Z++W) s)
      (twist (X++W) p) (twist (X++W) s) := by
    apply (g₀.step.based g₀.away).change
    · intro i h
      have v : i ∉ W := fun g => u i g h
      exact ⟨by simp [twist,v],twist_old v⟩
    · intro i h
      have v : i ∉ W := fun g => u i g h
      exact ⟨twist_old v,twist_old v⟩
    · intro i h
      have v : i ∉ Z := fun g => h (g₀.link.subset _ g)
      have f : i ∉ X := fun g => h (g₀.step.belongs _ g)
      simp [twist,v,f,g₀.zone i h]
  have k : Filters (pairing A) p s p s :=
    fun {_ _ _ _} h => ⟨_,h.contract leg.zero_slack⟩
  have n := append_outside g₀.step.belongs g₀.step.nodup m u
  have g := k.pivoted n (List.nodup_nil (α:=I))
    (by rw [BlockStep.append_cost,g₀.step.cost,a];rfl)
    (by rw [BlockStep.append_cost,g₀.step.side,d];rfl)
  exact r.law.filters.chain g

/-! W.9. Equality of the exact exterior inputs identifies the support bit for bit, and the total root price stays fixed. -/
theorem Flip.total (g₀ : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (n : W.Nodup) (g : ∀ i ∈ W, i ∉ c.zone) (d : w+weight p W = 0) :
    ∑ i, twist W q i = ∑ i, p i := by
  have e : ∑ i, twist W q i = ∑ i, twist (X++W) p i := by
    apply g₀.step.total
    · intro i h
      have u : i ∉ W := fun k => g i k h
      exact ⟨by simp [twist,u],twist_old u⟩
    · intro i h
      simp [twist,show i ∉ X from fun m => h (g₀.step.belongs i m),g₀.zone i h]
  rw [e,total_twist _ (append_outside g₀.step.belongs g₀.step.nodup n g),
    BlockStep.append_cost,g₀.step.cost,d,mul_zero,sub_zero]

theorem Flip.selected (g₀ : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (n : Y.Nodup) (d : x = A₀ (term F Y.reverse)) : Z.Perm Y := by
  apply term_order (F:=F) g₀.link.nodup n
  apply A₀.injective
  have e := g₀.link.raw g₀.step
  rwa [inverse,from_empty (List.nodup_reverse.mpr g₀.link.nodup),d] at e

theorem Flip.mask (a : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (e : Chose Δ c.zone A₀ x) : Exactly Δ c.zone Z := by
  obtain ⟨Y,n,m,h⟩ := e
  exact fun i => (a.selected n h).mem_iff.trans (m i)

/-! W.9 and D.3. A full upper reversal realizes exactly the principal pivot on the bottom contact table, with its scalar equation on every exterior input. -/
structure Exchange (c : Upper I) (ρ ρ' : I → I) (π p s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op)
    (A : Form F V) (w b : ℤ) (x : D) (Z W : List I) (q : I → ℤ)
    (P₁ : FamilyOut F I) (A₁ : Op) (H : Form F V) : Prop where
  shifted : ∃ B E X, Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X ∧
    H = form (rootStage A B X W)
  built : Build true c ρ' (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁
  legal : Legal (twist W q) (twist (Z++W) s) H
  nodup : (Z++W).Nodup
  regular : Regular (corner (physical (forestForm A A₀)) (Z++W))
  pivoted : Principal (Z++W) (physical (forestForm A A₀)) (physical (forestForm H A₁))
  value : ∀ z, vac (A.C (A₀ ((toggle F (Z++W)).symm z))) =
    vac (H.C (A₁ z)) * vac (A.C (term F W.reverse * x))

end

end Upper

end NR53.Wedge.Spin.Deferred
