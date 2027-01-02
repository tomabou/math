import NR15.Root.Vault

/-! Aggregation of component credits and subtraction of the active
path rebate. The rebate is covered by the surviving internal records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ}
  {k l u m n : ℕ} {r : Mem ℕ} {w : World} {g : Report}
  {x : Desk} {f : Mem ℕ} {a b : Cell}

theorem vault_weld (d : root e r k) (p : root e r l) (ne : k ≠ l)
    (n : ℕ) (f : Mem ℕ) (x : Desk) (g : Report) :
    vault n f e (redirect r l k) (x.weld k l g) +
      credit n f (size x.1 k) (x.2 k) + credit n f (size x.1 l) (x.2 l) =
    vault n f e r x + credit n f (size x.1 k + size x.1 l)
      (Cell.combine (x.2 k) (x.2 l) g) := by
  have b := mem_roots.mpr p
  have c := mem_erase.mpr ⟨ne,mem_roots.mpr d⟩
  have y : roots e (redirect r l k) = (roots e r).erase l := by
    ext i
    simp only [mem_roots,redirected d.2 ne,mem_erase,and_comm]
  let s := fun i => credit n f (size x.1 i) (x.2 i)
  let v := fun i => credit n f (size (x.weld k l g).1 i) ((x.weld k l g).2 i)
  have z : v k = credit n f (size x.1 k + size x.1 l) (Cell.combine (x.2 k) (x.2 l) g) := by
    simp [v,Desk.weld,size_attach,add_comm]
  have h : (∑ i ∈ ((roots e r).erase l).erase k, v i) =
      (∑ i ∈ ((roots e r).erase l).erase k, s i) := by
    refine sum_congr rfl fun i j => ?_
    have u := (mem_erase.mp j).1
    simp [v,s,Desk.weld,size_attach,u,store_other _ _ u]
  change (∑ i ∈ roots e (redirect r l k), v i) + s k + s l =
    (∑ i ∈ roots e r, s i) + _
  rw [y,← sum_erase_add _ _ b,← sum_erase_add _ v c,← sum_erase_add _ s c,h,z]
  omega

namespace World

theorem Loaded.cover (h : Loaded w) (t : Trail.Intact w.1 w.2.1)
    (c : Trail.Clean e r w.2.1) (n : ℕ) (f : Mem ℕ) :
    2 * level w ≤ vault n f e r w.1 + 2 := by
  let M := (range (level w-1)).image w.2.1.1.2
  have b : M ⊆ roots e r := by
    intro j q
    obtain ⟨i,p,rfl⟩ := mem_image.mp q
    rw [mem_range] at p
    exact mem_roots.mpr (c.active _ (lt_of_lt_of_le p (Nat.sub_le _ _)))
  have m : M.card = level w-1 := by
    have u : Set.InjOn w.2.1.1.2 (range (level w-1)) := by
      intro i p j q v
      simp only [mem_coe,mem_range] at p q
      exact Classical.byContradiction fun y => c.neq (lt_of_lt_of_le p (Nat.sub_le _ _))
        (lt_of_lt_of_le q (Nat.sub_le _ _)) y v
    exact (card_image_of_injOn u).trans (card_range _)
  have v : (∑ _i ∈ M, 2) ≤ vault n f e r w.1 := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset b)
    intro j q
    obtain ⟨i,p,rfl⟩ := mem_image.mp q
    rw [mem_range] at p
    have u := h i (by omega) (Or.inl (by omega))
    have a := t i (by unfold level at p; omega)
    simp only [credit,busy,ite_eq_left (And.intro a u)]
    omega
  simp only [sum_const,smul_eq_mul,m] at v
  omega

def idle (w : World) := if goal w = 0 then 1 else 0
def dead (w : World) := if level w = 0 then 0 else if (cell w).1 = false then 4 else 0

def reserve (n : ℕ) (f : Mem ℕ) (e : I → ℕ) (r : Mem ℕ) (w : World) :=
  vault n f e r w.1 + 2 + 5*(todo w).1 + idle w + dead w - 2 * level w

theorem Loaded.balance (h : Loaded w) (t : Trail.Intact w.1 w.2.1)
    (c : Trail.Clean e r w.2.1) (n : ℕ) (f : Mem ℕ) :
    reserve n f e r w + 2 * level w =
      vault n f e r w.1 + 2 + 5*(todo w).1 + idle w + dead w := by
  unfold reserve
  have := h.cover t c n f
  omega

end World
end NR15.Root.DNS
