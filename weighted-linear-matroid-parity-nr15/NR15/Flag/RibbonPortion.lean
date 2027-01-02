import NR15.Flag.RibbonPoint
/-! Disjoint nonempty side children admit distinct charges
in the difference of parent and continuing-child supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open NR15.Flag.Pf.Tag.Setting
namespace Retire
open TF


variable {B : Finset L}
    (u : Release x A τ f pay Y g T z q)
    (t : g < Level.depth x (R.hub k).val)
    (b : ↥(Children z k))

local notation "main₀" => (R.hub k)
local notation "old₀" => (z.hubs.hub (Subtype.val b))
local notation "own₀" => (Drain.owners z.hubs τ f)
local notation "all₀" => (portion x τ f B g main₀)
local notation "some₀" => (portion x τ f B (g+1) old₀)

include u t
theorem sub : some₀ ⊆ all₀ := by
  intro l h
  obtain ⟨v,m⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨v,u.beneath t b m⟩

theorem inside : some₀ = partID own₀ all₀ b.val := by
  ext l
  constructor
  · intro h
    exact mem_filter.mpr ⟨sub u t b h,(u.child t b _).mp (mem_filter.mp h).2⟩
  intro h
  obtain ⟨v,m⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp v).1,(u.child t b _).mpr m⟩

theorem marked (h : (some₀).Nonempty) : markedOn own₀ all₀ b.val := by
  obtain ⟨i,v⟩ := h
  rw [inside u t b] at v
  exact ⟨i,mem_filter.mp v⟩

theorem count :
    #(marks (Children z k) own₀ all₀ b.val) ≤ (all₀).card - (some₀).card := by
  rw [← card_sdiff_of_subset (sub u t b)]
  let it := fun l => z.hubs.ofAxis (τ.fst (f l))
  refine le_trans (b:=#((all₀ \ some₀).image it)) (card_le_card ?_) card_image_le
  intro j h
  simp only [Pf.Tag.Setting.marks,mem_filter] at h
  obtain ⟨_,⟨a,n⟩,l,v,m⟩ := h
  change it l = j at m
  refine mem_image.mpr ⟨l,mem_sdiff.mpr ⟨v,?_⟩,m⟩
  intro w
  rw [inside u t b] at w
  exact n (m.symm.trans (mem_filter.mp w).2)

end Retire
end NR15.Flag.Ordered

