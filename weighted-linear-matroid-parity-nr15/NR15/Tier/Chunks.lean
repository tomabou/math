import NR15.Tier.BundleCost

/-! Group all labels into consecutive bundles of width b+1.
Repeat the last label to fill the final bundle. Empty input creates no
bundle. In the result the outer index is the label, and k+1 is the
physical coordinate with external address k.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Sparse Matrix
variable {F W : Type} [Field F] {x : Input F} {n m i j : ℕ} {L : Mem Ids}

def groups (n m : ℕ) := if n = 0 then 0 else (n-1)/m + 1
def sublist (n m : ℕ) (L : Mem Ids) (i : ℕ) :=
  tab (0,fun _ => 0) m (fun j => L (min (i*m+j) (n-1)))

theorem sublist_eq (L : Mem Ids) (i n : ℕ) (p : j < m) :
    sublist n m L i j = L (min (i*m+j) (n-1)) := tab_in _ _ p

theorem sublist_mem (u : i < groups n m) (v : j < m) :
    ∃ k < n, sublist n m L i j = L k := by
  have r : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [groups,e] at u)
  exact ⟨min (i*m+j) (n-1),by omega, sublist_eq _ _ _ v⟩

theorem group_cover (r : j < n) (m : ℕ) : j/m < groups n m := by
  rw [groups,ite_eq_right (Nat.zero_lt_of_lt r).ne']
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem at_group (L : Mem Ids) (r : j < n) (p : 0 < m) :
    sublist n m L (j/m) (j%m) = L j := by
  rw [sublist_eq _ _ _ (Nat.mod_lt _ p),Nat.div_add_mod',min_eq_left (by omega)]

theorem group_bound (n : ℕ) (p : 0 < m) :
    groups n m*m ≤ n+m ∧ n ≤ groups n m*m := by
  by_cases e : n = 0
  · simp [e,groups]
  rw [groups,ite_eq_right e,Nat.succ_mul]
  have a := Nat.div_mul_le_self (n-1) m
  have b := Nat.div_add_mod' (n-1) m
  have d := Nat.mod_lt (n-1) p
  omega

theorem GreedySet.group (g : GreedySet x n L) (p : i < groups n m) :
    GreedySet x m (sublist n m L i) := by
  obtain ⟨W,fW,dW,K,f,leg,key,rep,price,greed⟩ := g
  refine ⟨W,fW,dW,K,f,leg,key,rep,price,?_⟩
  intro r
  obtain ⟨k,u,e⟩ := sublist_mem (L := L) p r.isLt
  rw [labels,e]
  exact greed ⟨k,u⟩

variable [DecidableEq F]

def chunks (x : Input F) (n : ℕ) (L : Mem Ids) (a : Mem ℕ) :=
  tab (fun _ _ => 0) (groups n (width x)) (fun i =>
    bundle x (width x) (sublist n (width x) L i) a)

def evaluated (x : Input F) (n : ℕ) (L : Mem Ids) (a : Mem ℕ) :=
  tab (fun _ => 0) n (fun j => chunks x n L a (j/width x) (j%width x))

theorem evaluated_at (x : Input F) (L : Mem Ids) (a : Mem ℕ) (r : j < n) :
    evaluated x n L a j =
      bundle x (width x) (sublist n (width x) L (j/width x)) a (j%width x) := by
  rw [evaluated,tab_in _ _ r,chunks,tab_in _ _ (group_cover r _)]

variable [Fintype W] [DecidableEq W]

theorem evaluated_realized {K : Matrix (B x) W F} {f : B x ⊕ W → F}
    {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ} {a : Mem ℕ} {key : Labels x → ℤ}
    (v : Represents x K f leg (locY x)) (t : Numbers x leg z a)
    (greed : ∀ i, labels x n L i ∈ greedy F (family K f leg) key)
    (pos : 0 < limit x) (j : Fin n) :
    ∃ c : F, c ≠ 0 ∧ (fun k => evaluated x n L a j.val (z k+1)) =
      c • wanted K f leg (labels x n L j) := by
  let m := width x
  let L' := sublist n m L (j.val/m)
  have r : ∀ i, labels x m L' i ∈ greedy F (family K f leg) key := by
    intro i
    obtain ⟨k,u,e⟩ := sublist_mem (L := L) (group_cover j.isLt m) i.isLt
    unfold L' labels
    rw [e]
    exact greed ⟨k,u⟩
  let h : Fin m := ⟨j.val%m,Nat.mod_lt _ (width_pos x)⟩
  have eq : labels x m L' h = labels x n L j := by
    rw [labels,labels]
    exact congrArg _ (at_group L j.isLt (width_pos x))
  have g := bundle_realized v t r pos h
  rw [eq] at g
  simp only [evaluated_at x L a j.isLt]
  exact g

end NR15.Tier.Builder
