import NR15.Flag.PaleSeed

/-! Every side block has two physical axes at least. Their total
and the old arms fit into the known parent width. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))



variable {b : ↥(Children z k)} (retain : z.hubs.hub b.val = R.hub k)
    (plain : ∀ t : ↥(Children z k), t ≠ b → ∀ i, z.hubs.ofAxis i = t.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)

local notation "M" => removeStem F (Hubs.hub R k)
local notation "J" => axis F (Hubs.hub R k)
local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)

def area (R : Hubs D H) (k : H) :=
  @Finset.filter (Fin N) (fun i => R.ofAxis i = k) (fun _ => Classical.propDecidable _) univ

theorem area_mem {k : H} : i ∈ area R k ↔ R.ofAxis i = k := by simp [area]
theorem arms_mem {k : H} :
    i ∈ Ledger.arms R k ↔ R.ofAxis i = k ∧ i ≠ R.hub k := by simp [Ledger.arms]

theorem length (R : Hubs D H) (k : H) : #(area R k) = #(Ledger.arms R k)+1 := by
  have g : insert (R.hub k) (Ledger.arms R k) = area R k := by
    ext i
    by_cases h : i = R.hub k
    · subst i; simp [area,R.own]
    simp [area,Ledger.arms,h]
  rw [← g,card_insert_of_notMem (by simp [Ledger.arms])]

theorem sizes (z : Layer R p s h P) (k : H) :
    ∑ i : ↥(Children z k), #(area z.hubs i.val) = #(area R k) := by
  let f := fun i : ↥(area R k) =>
    (⟨z.hubs.ofAxis i.val,(z.belongs _).trans (mem_filter.mp i.prop).2⟩ : ↥(Children z k))
  have u (j : ↥(Children z k)) :
      #((univ : Finset ↥(area R k)).filter fun i => f i = j) = #(area z.hubs j.val) := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext i
    constructor
    · intro h
      obtain ⟨j,t,rfl⟩ := mem_image.mp h
      exact area_mem.mpr (congrArg Subtype.val (mem_filter.mp t).2)
    intro t
    have p := area_mem.mp t
    have g : R.ofAxis i = k := (z.belongs _).symm.trans ((congrArg z.boss p).trans j.prop)
    exact mem_image.mpr ⟨⟨_,mem_filter.mpr ⟨mem_univ _,g⟩⟩,mem_filter.mpr
      ⟨mem_univ _,Subtype.ext p⟩,rfl⟩
  simpa only [sum_const,smul_eq_mul,mul_one,u,card_univ,Fintype.card_coe] using sum_fiberwise_of_maps_to (s:=univ) (t:=univ)
    (fun i _ => mem_univ (f i)) (fun _ => (1:ℕ))

variable (v : RankedPairs d b n)
include c seen v in
theorem bound : 2*n+(d b).n ≤ #(Ledger.arms R k) := by
  have w : (∑ i : Option (Pair d b), #(area z.hubs (v.parts i).val)) = #(area R k) :=
    (Fintype.sum_equiv v.parts _ (fun i => #(area z.hubs i.val)) (fun _ => rfl)).trans (sizes z k)
  have h (i : Pair d b) : 2 ≤ #(area z.hubs (v.parts (some i)).val) := by
    rw [length]
    obtain ⟨r,p⟩ := z.hubs.exists_tip (v.parts (some i)).val
    have n : 0 < #(Ledger.arms z.hubs (v.parts (some i)).val) :=
      card_pos.mpr ⟨z.hubs.tip r,arms_mem.mpr ⟨p,by rw [← p];exact z.hubs.diff _⟩⟩
    omega
  have w₀ := Finset.sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_congr v.order,Fintype.card_fin,smul_eq_mul] at w₀
  rw [Fintype.sum_option,length,length] at w
  rw [Ledger.length (z.loaded.shape c.data.odd) c.labels.1.forgetful (seen b)]
  change #(Ledger.arms z.hubs b.val)+1 + _ = _ at w
  omega
end Pale
end NR15.Flag.Ordered
