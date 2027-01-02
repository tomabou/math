import NR53.WideLabGather

/-! D.5. At the root the residual inputs cost zero, so a normalized physical dictionary has the exact legal prices and the same total sum. Its scalar row is determined on all exterior inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

namespace Replacement
variable (c : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)

include c

theorem total : ∑ i, q i = ∑ i, p i := by
  have e : ∑ i, q i = ∑ i, twist X p i :=
    c.step.total q (twist X p) (fun _ _ => ⟨rfl,rfl⟩)
      (fun i h => ((c.step.based c.away).away i h).1)
  rw [e,total_twist _ c.step.nodup,c.step.cost,mul_zero,sub_zero]

theorem colors (base : ∀ i ∉ α.zone, σ i = s i) : twist Z₀ σ = t := by
  ext i
  by_cases h : i ∈ α.zone
  · exact c.shade i h
  rw [twist,ite_eq_right (show i ∉ Z₀ from fun u => h (c.link.subset i u)),
    base i h,(c.away i h).2]

theorem root_filter (leg : Legal p s A) :
    Filters (rootStage A B X []) q t p s := by
  have k : Filters (pairing A) p s p s :=
    fun {_ _ _ _} h => ⟨_,h.contract leg.zero_slack⟩
  have g := k.pivoted c.step.nodup (List.nodup_nil (α:=I)) c.step.cost c.step.side
  rw [rootStage,List.append_nil]
  rw [twist_nil,twist_nil] at g
  exact (c.step.based c.away).law.filters.chain g

theorem value (u : vac (A.C x) ≠ 0) (z : D) :
    vac (A.C (A₀ ((toggle F Z₀).symm z))) =
      vac ((form (rootStage A B X [])).C (A₁ z)) * vac (A.C x) := by
  have e : vac (rootStage A B X [] 1) = vac (A.C x) := by
    rw [rootStage,List.append_nil]
    change vac (A.C (rewind B X 1)) = _
    rw [c.step.unit]
  rw [c.link.equation,← e]
  have d := vac_factor (rootStage_spin A c.step.spin X []) (e.trans_ne u) (A₁ z)
  rw [rootStage,List.append_nil] at d ⊢
  exact d

theorem commit (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p s A) (u : vac (A.C x) ≠ 0) :
    ∃ K : Form F (I → F), Dictionary α (twist Z₀ π) q (twist Z₀ σ) (physical K) ∧
      ∀ z, vac (A.C (A₀ ((toggle F Z₀).symm z))) = vac (K.C z) * vac (A.C x) := by
  have eq := c.colors base
  have v := a.change c.pairs
  have t₀ := odd_twist Z₀ o
  rw [eq] at v t₀ ⊢
  let H := form (rootStage A B X [])
  obtain ⟨Q',C₀,U,m,e,_,_⟩ := c.build.display t₀ v (c.root_filter leg).input
  refine ⟨forestForm H A₁,⟨Q',C₀,U,m,congrArg physical e⟩,?_⟩
  intro z
  rw [← forestForm_vac H c.build.operator c.link.fresh.one]
  exact c.value u z

end Replacement

/-! D.3 and D.5. Simultaneously restore all cuts. The result is an ordinary dictionary, valid on every input, with the same exposed pairs, remaining singletons and underlying branch lengths. -/
structure Restored (α : Structure I) (Ω : Set I) (π σ p : I → ℤ) (γ ξ : ℤ)
    (A : Form F (I → F)) (A₀ : Op) (Z₀ : List I) (q : I → ℤ) (K : Form F (I → F)) : Prop where
  nodup : Z₀.Nodup
  inside : ∀ i ∈ Z₀, i ∈ α.zone
  pairs : α.Closed Z₀
  hidden : ∀ i ∈ Z₀, i ∈ Ω
  price : weight π Z₀ = γ
  balance : weight σ Z₀ = ξ
  fixed : ∀ i ∉ α.zone, q i = p i
  total : ∑ i, q i = ∑ i, p i
  dictionary : Dictionary α (twist Z₀ π) q (twist Z₀ σ) (physical K)
  nonzero : vac (A.C (A₀ ((toggle F Z₀).symm 1))) ≠ 0
  equation : ∀ z, vac (A.C (A₀ ((toggle F Z₀).symm z))) =
    vac (K.C z) * vac (A.C (A₀ ((toggle F Z₀).symm 1)))

theorem Ready.vacuum (r : Ready α Ω π σ p s γ ξ Q A₀) (leg : Legal p s A) :
    ∃ x, Recover α Ω π σ p s γ ξ Q A₀ x ∧ vac (A.C x) ≠ 0 := by
  obtain ⟨x,y,⟨_,_,e,_,_,a⟩,v⟩ := witness (vac.toLinearMap.comp (exactForm p A).C) r.rich
    (show vac ((exactForm p A).C 1) ≠ 0 by rw [Form.one,map_one];exact one_ne_zero)
  have nz : y ≠ 0 := by intro t;rw [t,map_zero] at v;exact v rfl
  change vac ((exactForm p A).C y) ≠ 0 at v
  unfold exactForm at v
  rw [(e.contract leg.zero_slack).scalar.2,ite_eq_left rfl] at v
  exact ⟨x,a nz,v⟩

end NR53.Wedge.Spin.Deferred
