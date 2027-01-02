import NR15.Tier.Book

/-! A local book includes all nonempty tiers. Adjoining the empty
slot gives exactly the root interface, with independent rescalings. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree.Book
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Finset Submodule
variable {F I C L H : Type} [Field F] [DecidableEq I]
  {j : I} {v : C → I → F} {label : C → Finset L}
  {Q : H → Tagged F I L} {T : Set H} {k : ↥T}
  {P : H → FamilyOut F I} {owner : L → ↥T}
  {raw : ↥T → Finset L → Channel F I}

variable (g : Book (Q k.val) j v label) (c : Canonical Q P owner raw)
include g c

theorem exactSpoke (i : C) : ∃ t : F, t ≠ 0 ∧
    raw k (label i) = t • spoke F j (v i) := by
  obtain ⟨t,n,a,b,x,q⟩ := g.cert i
  exact ⟨t,n,c.complete _ _ _ ⟨a,b,x,q⟩⟩

theorem rescaled (i : Option C) : ∃ t : F, t ≠ 0 ∧
    vectors v i = t • response (coord F j) (raw k (unpack label i)) := by
  cases i with
  | none => exact ⟨1,one_ne_zero,by simp [vectors,unpack,c.blank,response]⟩
  | some i =>
    obtain ⟨t,n,e⟩ := g.exactSpoke c i
    exact ⟨t⁻¹,inv_ne_zero n,by rw [unpack,vectors,e,map_smul,spoke_read _ _ (g.free i),
      inv_smul_smul₀ n]⟩

theorem allIndependent : LinearIndependent F (raw k ∘ label) := by
  choose t n e using g.exactSpoke c
  rw [show raw k ∘ label = fun i => t i • (spoke F j ∘ v) i from funext e]
  exact g.strong.units_smul (fun i => Units.mk0 (t i) (n i))

theorem tiers (fixed : ∀ J, focus j (raw k J) = raw k J)
    (safe : Safe Q T) : Tiers F (raw k) Finset.card (unpack label) := by
  constructor
  · refine linearIndependent_option.mpr ⟨g.allIndependent c,?_⟩
    change raw k ∅ ∉ span F (Set.range (raw k ∘ label))
    rw [c.blank]
    have e : span F (Set.range (raw k ∘ label)) ≤
        LinearMap.ker (vac.toLinearMap : Channel F I →ₗ[F] F) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change vac (raw k (label i)) = 0
      obtain ⟨t,_,u⟩ := g.exactSpoke c i
      rw [u,map_smul,vac_spoke,smul_zero]
    intro q
    exact one_ne_zero (show (1:F) = 0 from (map_one vac).symm.trans (e q))
  intro d
  refine le_antisymm (above_comp_le _ _ _ _ _) (above_le ?_)
  intro J p
  by_cases ne : J = ∅
  · subst J
    exact mem_above (y := none) (w := Finset.card ∘ unpack label) F _ p
  by_cases placed : ∀ l ∈ J, owner l = k
  · obtain ⟨a,b,x,t⟩ := c.local_on _ _ placed
    have zero := safe _ k.property J ne _ ⟨a,b,x,t⟩
    have r := g.spoke_above t zero (fixed _)
    rw [← above_of_rescale F (u := raw k ∘ label) (v := spoke F j ∘ v)
      (g.exactSpoke c)] at r
    refine (show above F (raw k ∘ label) (labelCost label) J.card ≤ _ from ?_) r
    apply above_le
    intro i h
    exact mem_above (y := some i) (w := Finset.card ∘ unpack label) F _
      (p.trans (by change J.card ≤ (label i).card; unfold labelCost at h; exact_mod_cast h))
  push Not at placed
  rw [c.outside k J placed]
  exact zero_mem _

end NR15.Tier.Tree.Book
