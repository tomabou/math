import NR15.Root.Compact

/-! Realized weight tiers provide all entries of a root dictionary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}


variable [DecidableEq H] [Fintype (Pillar R f)]
  {Y : Pillar R f → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o u : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {label : ∀ i, Y i → Selection p} {v : ∀ i, Y i → Fin n → F}
  {owner : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}

variable {price paint : Fin n → ℤ} {fee : Fin p → ℤ}
  (a : Pure R f price paint fee owner raw)
  (b : ∀ i, Tier.Tiers F (raw i) Finset.card (label i))

def exactArms (raw : Pillar R f → Selection p → Channel F (Fin n))
    (label : ∀ i, Y i → Selection p) :=
  fun i => arm R f raw i ∘ label i

def levels (label : ∀ i, Y i → Selection p) :=
  fun i => Finset.card ∘ label i

include a b
theorem Pure.blanks (i : Pillar R f) : ∃ y, label i y = ∅ := by
  by_contra! h
  have m := (b i).expand (d:=0) (y:=∅) (Nat.zero_le _)
  have e : Tier.above F (raw i ∘ label i) (Finset.card ∘ label i) 0 ≤
      LinearMap.ker vac.toLinearMap := by
    apply Tier.above_le
    intro y _
    rw [LinearMap.mem_ker]
    change vac (raw i (label i y)) = 0
    rw [a.wedge _ _ (h y).ne_empty,basisElt,map_mul,vac_gen,zero_mul]
  have q : vac (raw i ∅) = 0 := e m
  rw [a.blank,map_one] at q
  exact one_ne_zero q

theorem Pure.tiers :
    ∃ o, Candidates owner raw o (exactArms raw label) label (levels label) := by
  choose o h using a.blanks b
  have empty (i) (y : Y i) (p : label i y = ∅) : y = o i :=
    (b i).independent.injective (congrArg (raw i) (p.trans (h i).symm))
  have site (i) (y : Y i) (j) (m : j ∈ label i y) : owner j = i := by
    by_contra t
    exact (b i).independent.ne_zero y (a.outside _ _ ⟨j,m,t⟩)
  have cols : letters o (exactArms raw label) = fun i => raw i ∘ label i := by
    funext i y
    unfold letters
    split
    · rename_i e
      subst y
      rw [Function.comp_apply,h,a.blank]
    rename_i ne
    exact (a.wedge i (label i y) (fun r => ne (empty _ _ r).symm)).symm
  refine ⟨o,?_,?_,empty⟩
  · rw [cols]
    exact Slots.of_tiers site b
  intro i y n
  simp only [levels,Function.comp_apply,h,card_empty]
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun r => n (empty _ _ r).symm)

end NR15.Root.Tags
