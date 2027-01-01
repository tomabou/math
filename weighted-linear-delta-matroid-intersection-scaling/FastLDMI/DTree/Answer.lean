import FastLDMI.DTree.Branch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

variable {α : Fin k} {p : Processor K} {M N : ℕ} {U : ℝ} {exec : Inquiry V K}
    {φ : V → ℕ} {r : W → K}

/-! # Structural recursion on the number of jobs in the prefix

On an unrelated job the only operations are the prefix decrement,
one entry lookup and a comparison against the physical centre.
-/

def transfer (p : Processor K) (exec : Inquiry V K) (φ : V → ℕ)
    (t : ℕ) (s : Traverse.Entry V K) : Inquiry V K :=
  fun v ρ h r =>
  let x := if ρ h = s.item.hub then branch p exec φ t s v ρ h r else exec v ρ h r
  ⟨x.value,x.cost+steps [.read,.jump,.read,.add,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.write]⟩

theorem advance_time {n x y : ℕ} (u : 1 ≤ U) (d : (n:ℝ) ≤ U*x) (h : x+100 ≤ y) :
    ((n+30:ℕ):ℝ) ≤ U*y := by
  rw [Nat.cast_add]
  refine (add_le_add d (le_mul_of_one_le_left (by positivity) u)).trans ?_
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (zero_le_one.trans u)

theorem transfer_ok (eng : Engine K p N M U) (n : Fintype.card V ≤ N)
    (q : Flags J φ) (resp : Responds z σ α.isLt.le U M exec) :
    Responds z σ α.isLt U M (transfer p exec φ α.val (J α)) := by
  intro W _ _ v ρ h r a g
  have o : Fintype.card W ≤ N := (Fintype.card_le_of_injective ρ a.span.inj).trans n
  by_cases m : ρ h = (J α).item.hub
  · dsimp only [transfer]; rw [if_pos m]
    exact branch_ok eng o a m resp v q g
  dsimp only [transfer]; rw [if_neg m]
  obtain ⟨f,b,u⟩ := resp v ρ h r (a.skip (z.step α) m) g
  exact ⟨f.skip a m,b,advance_time eng.large u (reserve_skip a m _)⟩

variable [DecidableEq K]

def initial (x : Traverse.State V K) (B : Matrix V V K) : Inquiry V K :=
  fun v ρ h r =>
  let y := sprout v ρ x B h r
  ⟨y.value,y.cost + steps [.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

theorem initial_ok (u : 1 ≤ U) (c : z.contact = Route.roots (z.stage 0)) :
    Responds z σ (Nat.zero_le k) U M (initial (z.stage 0) z.contact) := by
  intro W _ _ v ρ h r a g
  haveI : Nonempty W := ⟨h⟩
  obtain ⟨f,b,t⟩ := sprout_spec a c σ v g
  refine ⟨f,b,?_⟩
  let y := sprout v ρ (z.stage 0) z.contact h r
  change ((y.cost+10:ℕ):ℝ) ≤ U*(reserve M J 0 ρ y.value:ℝ)
  refine (Nat.cast_le.mpr (show y.cost+10 ≤ reserve M J 0 ρ y.value from ?_)).trans
    (le_mul_of_one_le_left (by positivity) u)
  unfold reserve
  refine le_trans ?_ (pool_floor Fintype.card_pos)
  change y.cost ≤ _ at t
  omega

def answer (p : Processor K) (x : Traverse.State V K) (B : Matrix V V K)
    (φ : V → ℕ) (J : Jobs V K k) : (t : ℕ) → t ≤ k → Inquiry V K
  | 0,_ => initial x B
  | t+1,d => transfer p (answer p x B φ J t (Nat.le_of_succ_le d)) φ t (J ⟨t,d⟩)

theorem answer_ok (eng : Engine K p N M U) (n : Fintype.card V ≤ N)
    (q : Flags J φ) (c : z.contact = Route.roots (z.stage 0)) (σ : V ≃ Fin m) (d : t ≤ k) :
    Responds z σ d U M (answer p (z.stage 0) z.contact φ J t d) := by
  induction t with
  | zero => exact initial_ok eng.large c
  | succ t ih =>
    exact transfer_ok (α:=⟨t,d⟩) eng n q (ih (Nat.le_of_succ_le d))

end
end FastLDMI.DTree
