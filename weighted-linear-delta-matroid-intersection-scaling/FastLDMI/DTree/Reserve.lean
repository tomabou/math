import FastLDMI.DTree.Pool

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

/-! # Reserving time in disjoint subtrees -/

variable {G : W → I} {α : Fin k} {M : ℕ} {U : ℝ}

def area (s : Traverse.Entry V K) := s.charge.2

omit [DecidableEq W] in
theorem area_eq (w : Warp s ρ o h) (a : Good s) :
    area s = volume s * (Fintype.card W)^2 := by
  unfold area volume Traverse.Entry.charge
  cases s.frame <;> simp [Inventory.size_span (w.deck a)]

def reserve (M : ℕ) (J : Jobs V K k) (t : ℕ) (ρ : W → V) (b : Answer W K) :=
  pool M (Fintype.card W) b.chosen.card (portion volume J t ρ)
    (portion area J t ρ) t

def price (U : ℝ) (M : ℕ) (J : Jobs V K k) (t : ℕ) (ρ : W → V)
    (G : W → I) : Online.Fee G K :=
  fun i b => U * ((reserve M J t (below ρ G i) b : ℕ) : ℝ)

omit [DecidableEq W] [Fintype I] [Field K] in
theorem price_nonneg (u : 1 ≤ U) (M : ℕ) (J : Jobs V K k) (t : ℕ) (ρ : W → V)
    (G : W → I) (i : I) (b : Answer (Part G i) K) :
    0 ≤ price U M J t ρ G i b := mul_nonneg (zero_le_one.trans u) (by positivity)

omit [Field K] in
theorem chosen_sum (c : Replies G K) :
    ∑ i, (c i).chosen.card = (choices c).card := by
  rw [card_sum G]
  simp only [choices,cut_paste]

omit [Field K] in
theorem reserve_split (J : Jobs V K k) (t : ℕ) (ρ : W → V) (c : Replies G K) :
    ∑ i, reserve M J t (below ρ G i) (c i) ≤
      (∑ i, potential (Fintype.card (Part G i))) *
        stipend M (Fintype.card W) ((choices c).card + portion volume J t ρ) +
        (Fintype.card W*t + portion area J t ρ)*2000 :=
  pool_split (a:=fun i => Fintype.card (Part G i)) (f:=fun i => (c i).chosen.card)
    (v:=fun i => portion volume J t (below ρ G i))
    (y:=fun i => portion area J t (below ρ G i)) (partition_sum G) (chosen_sum c)
    (portion_split _ _ _ _ G).symm (portion_split _ _ _ _ G).symm

theorem reserve_up (z : Route.Locus policy J) (w : Warp (J α) ρ o h)
    {u : Registry (down (J α) ρ)} (a : Registry.Active J α ρ u)
    {c : Replies (down (J α) ρ) K} {b : Answer W K} (e : b.chosen = choices c) :
    (∑ i, reserve M J α (below ρ (down (J α) ρ) i) (c i)) +
      (small (down (J α) ρ)+1)*stipend M (Fintype.card W) (b.chosen.card+u.busy.card) +
      1000 * area (J α) ≤ reserve M J (α.val+1) ρ b := by
  have t := potential_split (down (J α) ρ) h
  have s := small_pos (w.branching (z.step α))
  rw [reserve,w.portion volume,w.portion area,e]
  have e := reserve_split (M:=M) J α ρ c
  refine (pool_up (b:=small (down (J α) ρ)) (x:=area (J α)) ?_ e a.size).trans ?_
  · omega
  exact pool_mono le_rfl (Nat.le_add_right _ _) le_rfl le_rfl

omit [DecidableEq W] in
theorem reserve_skip (p : Slice (z.stage (α.val+1)) ρ h) (n : ρ h ≠ (J α).item.hub)
    (b : Answer W K) : reserve M J α ρ b + 100 ≤ reserve M J (α.val+1) ρ b := by
  haveI : Nonempty W := ⟨h⟩
  rw [reserve,reserve,p.portion n volume,p.portion n area]
  exact pool_skip Fintype.card_pos

end
end FastLDMI.DTree
