import NR15.Root.MdPrint
import NR15.Root.MdExact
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

theorem Taped.display_refined (a : Taped (WrittenAt σ) true 0 c ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (g : c.uniform s) (m : Legal p s K)
    (sh : σ.Shows c.nodes A₀) :
    ∃ P₁ B A H, Display true c ρ π p s P₁ B A ∧ Residue c π s H ∧
      forestForm K A₀ = H.plus (forestForm A B) ∧
      (∀ x, A.C (B (H.C x)) = K.C (A₀ x)) ∧
      Kept (WrittenAt σ) true 0 c ρ π p s P₁ B ∧ σ.Shows c.nodes B ∧
      ∃ Q, Refined true c ρ π p s Q P₁ B H := by
  obtain ⟨_,Q,B,H,h,tape,f⟩ := a.save o g (inner_legal _ m)
  have e (x) : (outerBlock c.full K).C (B (H.C x)) = K.C (A₀ x) := by
    rw [← baked_apply,f,← Form.combine,partition_block]
  refine ⟨Q,B,outerBlock c.full K,H,⟨h.tree,outer_legal _ m,out_zero _ _⟩,h.residue,?_,e,tape,?_,_,h⟩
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

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

def Rich (τ : Session F I) (α : Upper I) (ρ : I → I) (π q σ : I → ℤ)
    (K : Form F (I → F)) :=
  ∃ Q B A H, Upper.Display true α ρ π q σ Q B A ∧ Upper.Residue α π σ H ∧
    K = H.plus (forestForm A B) ∧ Upper.Kept (WrittenAt τ) true 0 α ρ π q σ Q B ∧
    τ.Shows α.nodes B ∧ τ.Balanced 0 α.nodes α.zone q ∧
      ∃ Q₀, Upper.Refined true α ρ π q σ Q₀ Q B H

set_option maxHeartbeats 1200000 in
theorem Reclaimed.issued (r₀ : Reclaimed τ grades Δ 0 (LinearEquiv.refl _ _) α ρ Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i)
    (a : α.uniform σ) (leg : Legal p s A) (n : vac (A.C x) ≠ 0) :
    ∃ ρ' Z₀ q t P A₁ B E X K,
      Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
      Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K ∧ Exactly Δ α.zone Z₀ ∧
      Rich τ α ρ' (twist Z₀ π) q (twist Z₀ σ) K ∧
      Marks τ grades 0 α.nodes α.zone (twist Z₀ σ) := by
  obtain ⟨ρ',Z₀,q,t,P,A₁,B,E,X,c,sel,m⟩ := r₀
  have eq := c.colors base
  subst t
  let H := form (rootStage A B X [])
  have z := m.balance
  have w := m.shows
  have mk := m.marks
  rw [zero_add] at z w mk
  obtain ⟨Q',B',A',H',v,u,r,_,tape,shows,refined⟩ := m.tape.display_refined (odd_twist Z₀ o) (a.turn c.pairs) (c.root_filter leg).input w
  have g : A₀ ((toggle F Z₀).symm 1) = x := by
    rw [c.link.equation,c.link.fresh.one,c.step.unit]
  refine ⟨ρ',Z₀,q,_,P,A₁,B,E,X,forestForm H A₁,c,
    ⟨c.link.nodup,c.link.subset,c.pairs,c.hidden,c.price,c.balance,
      fun i h => (c.away i h).1,c.total,⟨Q',B',H',A',v,u,r⟩,by rwa [g],?_⟩,sel,⟨Q',B',A',H',v,u,r,tape,shows,z,refined⟩,mk⟩
  intro z
  rw [← forestForm_vac H c.build.operator c.link.fresh.one,g]
  exact c.value n z

/-! After recovery the physical word, the exact table and the selected labels belong to the same successful execution. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

theorem Booked.issue (a₀ : Booked τ grades Δ 0 signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (base : ∀ i ∉ α.zone, σ i = s i) (a : α.uniform σ)
    (leg : Legal p s A) (k : Every Θ S₀ J₀ y)
    (nonzero : vac ((forestForm A A₀).C y) ≠ 0)
    (selected : footprint signs J₀ = Δ)
    (start : τ.Start Δ 0 α.zone π) :
    ∃ x ρ' Z₀ q t P A₂ B E X K, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₁ x Z₀ q t P A₂ B E X ∧
      Restored α ρ ρ' Ω π σ p γ ξ A A₁ Z₀ q K ∧
      (∀ i, i ∈ Z₀ ↔ i ∈ Δ) ∧
      Rich τ α ρ' (twist Z₀ π) q (twist Z₀ σ) K ∧
      Marks τ grades 0 α.nodes α.zone (twist Z₀ σ) := by
  subst Δ
  have n : y ≠ 0 := fun e => nonzero (by rw [e,map_zero,map_zero])
  obtain ⟨_,x,z,v,r⟩ := a₀.sound k n
  have h : vac ((exactForm p A).C z) ≠ 0 := by
    unfold exactForm
    rw [(v.contract leg.zero_slack).scalar.2,ite_eq_left rfl,forestForm_vac A a₀.base.physical
      a₀.base.confined.one]
    exact nonzero
  have nz : z ≠ 0 := fun e => h (by rw [e,map_zero,map_zero])
  obtain ⟨Y,u⟩ := r.tracked.source nz
  have sel (i) : i ∈ footprint signs J₀ ↔ i ∈ α.zone ∧ i ∈ footprint signs J₀ :=
    ⟨fun d => ⟨u.inside _ ((u.labels i).mpr d),d⟩,And.right⟩
  have pre : Prior τ 0 α.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,τ.first⟩
  unfold exactForm at h
  rw [(r.tracked.sample.2.2.1.contract leg.zero_slack).scalar.2,ite_eq_left rfl] at h
  obtain ⟨ρ',Z₀,q,t,P,A₂,B,E,X,K,c,g,_,sv,mk⟩ :=
    (r.make nz sel pre start).issued o base a leg h
  exact ⟨x,ρ',Z₀,q,t,P,A₂,B,E,X,K,c,g,c.identifies u,sv,mk⟩

end



theorem Replacement.equal_output {K M H : Form F (I → F)} {Q₀ : FamilyOut F I}
    (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (m : Restored α ρ ρ' Ω π σ p γ ξ A A₀ Z₀ q K)
    (leg : Legal p s A)
    (r : Upper.Refined true α ρ' (twist Z₀ π) q (twist Z₀ σ) Q₀ Q' C H)
    (legal : Legal q (twist Z₀ σ) M)
    (eq : K = H.plus (forestForm M C)) :
    ∀ Z : Finset I, (∀ i ∈ Z, i ∉ α.zone) → (Possible Q p A Z ↔ Possible Q' q M Z) := by
  intro Z sep
  have f₀ := test_relabel (K:=K) (A:=M) r.reads r.sound legal r.confined
    (fun z => by rw [eq,Form.combine,← forestForm_vac _ r.tree.build.operator r.tree.build.confined.one,Upper.baked_apply]) r.span.symm sep
  have eq : ∑ i ∈ Z, q i = ∑ i ∈ Z, p i := sum_congr rfl fun i h => m.fixed i (sep i h)
  rw [f₀,eq]
  exact c.support leg m sep

end NR53.Wedge.Spin.Deferred.Nested

