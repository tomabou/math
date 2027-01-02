import NR15.Root.MdPanel
import NR15.Root.MdNormalize

/-! Selective restoration of an upper dictionary containing deeper deferred leaves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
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
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

namespace Replacement
variable (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)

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
    ∃ Q C H U K, Upper.Display true α ρ' (twist Z₀ π) q (twist Z₀ σ) Q C U ∧
      Upper.Residue α (twist Z₀ π) (twist Z₀ σ) H ∧ K = H.plus (forestForm U C) ∧
      ∀ z, vac (A.C (A₀ ((toggle F Z₀).symm z))) = vac (K.C z) * vac (A.C x) := by
  have eq := c.colors base
  have v := a.turn c.pairs
  have t₀ := odd_twist Z₀ o
  rw [eq] at v t₀ ⊢
  let L := form (rootStage A B X [])
  obtain ⟨Q',C₀,U,H,m,t,e,_⟩ := c.build.display t₀ v (c.root_filter leg).input
  refine ⟨Q',C₀,H,U,forestForm L A₁,m,t,e,?_⟩
  intro z
  rw [← forestForm_vac L c.build.operator c.link.fresh.one]
  exact c.value u z

end Replacement

structure Restored (α : Upper I) (ρ ρ' : I → I) (Ω : Set I) (π σ p : I → ℤ) (γ ξ : ℤ)
    (A : Form F (I → F)) (A₀ : Op) (Z₀ : List I) (q : I → ℤ) (K : Form F (I → F)) : Prop where
  nodup : Z₀.Nodup
  inside : ∀ i ∈ Z₀, i ∈ α.zone
  pairs : α.Changed ρ ρ' Z₀
  hidden : ∀ i ∈ Z₀, i ∈ Ω
  price : weight π Z₀ = γ
  balance : weight σ Z₀ = ξ
  fixed : ∀ i ∉ α.zone, q i = p i
  total : ∑ i, q i = ∑ i, p i
  dictionary : ∃ Q C H U, Upper.Display true α ρ' (twist Z₀ π) q (twist Z₀ σ) Q C U ∧
      Upper.Residue α (twist Z₀ π) (twist Z₀ σ) H ∧ K = H.plus (forestForm U C)
  nonzero : vac (A.C (A₀ ((toggle F Z₀).symm 1))) ≠ 0
  equation : ∀ z, vac (A.C (A₀ ((toggle F Z₀).symm z))) =
    vac (K.C z) * vac (A.C (A₀ ((toggle F Z₀).symm 1)))

theorem Replacement.completed (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) (n : vac (A.C x) ≠ 0) :
    ∃ K, Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K := by
  obtain ⟨Q',C,H,U,K,m,t',v,e⟩ := c.commit o base a leg n
  have g : A₀ ((toggle F Z₀).symm 1) = x := by
    rw [c.link.equation,c.link.fresh.one,c.step.unit]
  exact ⟨K,⟨c.link.nodup,c.link.subset,c.pairs,c.hidden,c.price,c.balance,
    fun i h => (c.away i h).1,c.total,⟨Q',C,H,U,m,t',v⟩,by rwa [g],fun z => by rw [g];exact e z⟩⟩

theorem Panel.complete (a₀ : Panel τ Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) (k : Every Θ S₀ J₀ y)
    (nonzero : vac ((forestForm A A₀).C y) ≠ 0) :
    ∃ x ρ' Z₀ q t P A₂ B E X K, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₁ x Z₀ q t P A₂ B E X ∧
      Restored α ρ ρ' Ω π σ p γ ξ A A₁ Z₀ q K ∧
      ∀ i, i ∈ Z₀ ↔ i ∈ footprint τ J₀ := by
  have n : y ≠ 0 := fun e => nonzero (by rw [e,map_zero,map_zero])
  obtain ⟨_,x,z,v,r⟩ := a₀.sound k n
  have h : vac ((exactForm p A).C z) ≠ 0 := by
    unfold exactForm
    rw [(v.contract leg.zero_slack).scalar.2,ite_eq_left rfl,forestForm_vac A a₀.physical
      a₀.confined.one]
    exact nonzero
  have nz : z ≠ 0 := fun e => h (by rw [e,map_zero,map_zero])
  obtain ⟨Y,u⟩ := r.source nz
  obtain ⟨ρ',Z₀,q,t,P,A₂,B,E,X,c⟩ := r.recover nz
  unfold exactForm at h
  rw [(r.sample.2.2.1.contract leg.zero_slack).scalar.2,ite_eq_left rfl] at h
  obtain ⟨K,g⟩ := c.completed o base a leg h
  exact ⟨x,ρ',Z₀,q,t,P,A₂,B,E,X,K,c,g,c.identifies u⟩

end NR53.Wedge.Spin.Deferred.Nested
