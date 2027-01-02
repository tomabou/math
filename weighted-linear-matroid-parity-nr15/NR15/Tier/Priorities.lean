import NR15.Tier.Palette
import NR15.Tier.Extract

/-!
Recover primary objective values from the original integer arrays.
This scan de-duplicates repeated sparse numbers. No numerical perturbation
or other secondary tie-breaker is needed here.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse Finset

variable {F : Type} [Field F]

def listSum (x : Input F) (j : Mem ℕ) (n : ℕ) :=
  NR53.scan (0:ℤ) (fun i s => s - price x (j i)) n

def listValue (x : Input F) (l : Ids) :=
  let w := (add (limit x) nil l).1
  listSum x w.2.1 w.1

def priorities (x : Input F) (n : ℕ) (L : Mem Ids) :=
  tab (0:ℤ) n (fun i => listValue x (L i))

theorem add_size (N : ℕ) (l : Ids) : (add N nil l).1.1 ≤ l.1 := by
  rcases l with ⟨n,L⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let c := add N nil (n,L)
    change (put N c (L n)).1.1 ≤ n+1
    change c.1.1 ≤ n at ih
    unfold Sparse.put
    split_ifs <;> first | exact Nat.succ_le_succ ih | exact Nat.le_succ_of_le ih

omit [Field F] in
theorem listSum_eq (x : Input F) (j : Mem ℕ) (n : ℕ) :
    listSum x j n = -∑ i ∈ range n, price x (j i) := by
  induction n with
  | zero => simp [listSum,NR53.scan]
  | succ n ih =>
    change listSum x j n - price x (j n) = _
    rw [ih,sum_range_succ]
    omega

theorem listValue_eq (x : Input F) (l : Ids) :
    listValue x l = score x (touched (even x).pairs l) := by
  let N := (even x).pairs
  let g := add N nil l
  have r : support N g = touched N l := by rw [show g = add N nil l from rfl,add_support,nil_support,empty_union]
  have h : Indexed g.2 N g.1 := (nil_valid N).add l
  have eq : univ.image (mapSlot h) = touched N l := by
    rw [← r]
    apply coe_injective
    rw [coe_image,coe_univ,Set.image_univ,map_range]
    rfl
  change listSum x g.1.2.1 g.1.1 = -∑ j ∈ touched N l, (even x).weight j
  rw [listSum_eq,← eq,sum_image (map_inj h).injOn,
    ← Fin.sum_univ_eq_sum_range (fun i => price x (g.1.2.1 i)) g.1.1]
  congr 1
  apply sum_congr rfl
  intro i _
  have t : g.1.2.1 i.val < limit x := (h.lower _ i.isLt).1
  exact (tab_in 0 (price x) t).symm

theorem priorities_eq (x : Input F) (n : ℕ) (L : Mem Ids) (i : Fin n) :
    priorities x n L i.val = score x (labels x n L i) := by
  rw [priorities,tab_in _ _ i.isLt,listValue_eq]
  rfl

end NR15.Tier.Builder
