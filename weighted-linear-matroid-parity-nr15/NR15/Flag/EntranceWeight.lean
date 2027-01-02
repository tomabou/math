import NR15.Flag.EntranceSolve

/-! Charge immutable label expansions to disjoint descendant sets.
A tiny pair requires no recursive budget above the leaf itself. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


def under (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  univ.filter fun b => Fold.bot a ≤ Fold.bot b ∧ Fold.hub b₀ b ∈ Fold.Body b₀ a
def tax (b₀ : Level.Sound N x) (a : Fold.Slot x) := 18+4*darkSize b₀ a
def limit (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  ∑ j ∈ under b₀ a, tax b₀ j

def branch (b₀ : Level.Sound N x) (a : Fold.Slot x) (z : Layer R p s h P)
    (k : H) (l : ↥(TF.Children z k)) :=
  univ.filter fun j => Fold.bot a < Fold.bot j ∧ z.hubs.ofAxis (Fold.hub b₀ j) = l.val

theorem own_tax (b₀ : Level.Sound N x) (a : Fold.Slot x) :
    a ∈ under b₀ a :=
  mem_filter.mpr ⟨mem_univ _,le_rfl,Fold.home _ _⟩

include r c

theorem inside_branch (p : Fold.Child r.sound a a') (e : Fold.hub r.sound a' = tip l) :
    under r.sound a' ⊆ branch r.sound a z k l := by
  intro i h
  obtain ⟨_,b,u⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,p.bot.trans_le b,(c.align p e).mp u⟩

theorem segment_charge (l : ↥(TF.Children z k)) :
    amount r a z k (limit r.sound) l ≤ ∑ j ∈ branch r.sound a z k l, tax r.sound j := by
  by_cases t : z.hubs.Broad l.val
  · obtain ⟨a',p,e⟩ := c.lower t
    rw [amount_eq r c p e]
    exact sum_le_sum_of_subset (inside_branch r c p e)
  rw [amount_zero r c t]
  exact Nat.zero_le _

theorem subset_branch :
    univ.biUnion (branch r.sound a z k) ⊆ (under r.sound a).erase a := by
  intro i m
  obtain ⟨l,_,p⟩ := mem_biUnion.mp m
  obtain ⟨_,d,b⟩ := mem_filter.mp p
  have g := (mem_filter.mp ((c.cell l).mpr b)).1
  exact mem_erase.mpr ⟨fun t => d.ne (congrArg Fold.bot t.symm),
    mem_filter.mpr ⟨mem_univ _,d.le,Fold.shrink _ _ g⟩⟩

theorem total_charges :
    tax r.sound a + ∑ l, amount r a z k (limit r.sound) l ≤ limit r.sound a := by
  have sep : Set.PairwiseDisjoint (↑(univ : Finset (↥(TF.Children z k)))) (branch r.sound a z k) := by
    intro i _ j _ h
    exact disjoint_left.mpr (fun _ w v => h (Subtype.ext
      ((mem_filter.mp w).2.2.symm.trans (mem_filter.mp v).2.2)))
  calc
    _ ≤ tax r.sound a + ∑ l, ∑ j ∈ branch r.sound a z k l, tax r.sound j :=
      Nat.add_le_add_left (sum_le_sum fun l _ => segment_charge r c l) _
    _ = tax r.sound a + ∑ j ∈ univ.biUnion (branch r.sound a z k), tax r.sound j := by
      rw [sum_biUnion sep]
    _ ≤ tax r.sound a + ∑ j ∈ (under r.sound a).erase a, tax r.sound j :=
      Nat.add_le_add_left (sum_le_sum_of_subset (subset_branch r c)) _
    _ = _ := add_sum_erase _ _ (own_tax _ _)

include light mounted best
theorem tag_cost :
    TF.tagCost C (TF.heavyArms C b) (amount r a z k (limit r.sound)) + 4 ≤
      limit r.sound a := by
  have t := (assign_actual r c mounted light).dark_quota r c best light.white
  have y := total_charges r c
  unfold tax darkSize at y
  unfold TF.tagCost
  omega

end Bottom
end NR15.Flag.Ordered
