import Rank2.Internal.AuditTree

/-! Cutting off formally present but infeasible paths. This gives a
syntactic bound on *every* path and an explicit (exponential) node bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Tree

variable {B : Wire} {n k : ℕ} {K : Type} [Field K] [DecidableEq K]

def depth : {n : ℕ} → Tree B n → ℕ
  | _,.ret _ => 0
  | _,.literal _ q => 1 + q.depth
  | _,.binary o _ _ q => o.cost + q.depth
  | _,.split _ p q => 1 + max p.depth q.depth

def nodes : {n : ℕ} → Tree B n → ℕ
  | _,.ret _ => 1
  | _,.literal _ q => 1 + q.nodes
  | _,.binary _ _ _ q => 1 + q.nodes
  | _,.split _ p q => 1 + p.nodes + q.nodes

def cut (z : ∀ k, B (Fin k)) : {n : ℕ} → Tree B n → ℕ → Tree B n
  | _,.ret y,_ => .ret y
  | _,.literal b q,w =>
    if 1 ≤ w then .literal b (cut z q (w-1)) else .ret (z _)
  | _,.binary o i j q,w =>
    if o.cost ≤ w then .binary o i j (cut z q (w-o.cost)) else .ret (z _)
  | _,.split i p q,w =>
    if 1 ≤ w then .split i (cut z p (w-1)) (cut z q (w-1)) else .ret (z _)

theorem cut_depth (z : ∀ k, B (Fin k)) (t : Tree B n) (w : ℕ) :
    (cut z t w).depth ≤ w := by
  induction t generalizing w with
  | ret y => simp [cut,depth]
  | literal b q ih =>
    rw [cut]; split <;> simp only [depth]
    · have := ih (w-1); omega
    · exact Nat.zero_le _
  | binary o i j q ih =>
    rw [cut]; split <;> simp only [depth]
    · have := ih (w-o.cost); omega
    · exact Nat.zero_le _
  | split i p q hp hq =>
    rw [cut]; split <;> simp only [depth]
    · have := hp (w-1); have := hq (w-1); omega
    · exact Nat.zero_le _

private theorem nodes_step (u v a b c : ℕ) (hu : u+1 ≤ 2^(a+1)) (hv : v+1 ≤ 2^(b+1))
    (ha : a < c) (hb : b < c) : 1+u+v+1 ≤ 2^(c+1) := by
  have hs := hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have ht := hv.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [pow_succ]; omega

theorem nodes_bound (t : Tree B n) : t.nodes + 1 ≤ 2^(t.depth+1) := by
  induction t with
  | ret y => simp [nodes,depth]
  | literal b q ih =>
    rw [nodes,depth]
    exact nodes_step _ 0 _ 0 _ ih (by decide) (by omega) (by omega)
  | binary o i j q ih =>
    rw [nodes,depth]
    have : 0 < o.cost := by cases o <;> decide
    exact nodes_step _ 0 _ 0 _ ih (by decide) (by omega) (by omega)
  | split i p q hp hq =>
    rw [nodes,depth]
    exact nodes_step _ _ _ _ _ hp hq (by omega) (by omega)

theorem run_cut (z : ∀ k, B (Fin k)) (h : K → ℕ) (t : Tree B n) (x : Fin n → K)
    (w : ℕ) (hw : (t.run h x).work ≤ w) : (cut z t w).run h x = t.run h x := by
  induction t generalizing w with
  | ret y => rfl
  | literal b q ih =>
    simp only [run,Run.bind_work,Run.step] at hw
    rw [cut,ite_eq_left (by omega),run,run]
    let u : K := if b then 1 else 0
    have hu := ih (attach u x) (w-1) (by unfold u; omega)
    simp only [Run.bind,Run.step,u] at hu ⊢
    rw [hu]
  | binary o i j q ih =>
    simp only [run,Run.bind_work,Run.step] at hw
    rw [cut,ite_eq_left (by omega),run,run]
    have hu := ih (attach (o.eval (x i) (x j)) x) (w-o.cost) (by omega)
    simp only [Run.bind,Run.step]
    rw [hu]
  | split i p q hp hq =>
    simp only [run,Run.bind_work,Run.step] at hw
    rw [cut,ite_eq_left (by omega),run,run]
    simp only [Run.bind,Run.step]
    by_cases he : decide (x i = 0) = true
    · simp only [he,ite_true] at hw ⊢
      rw [hp x (w-1) (by omega)]
    · simp only [he,Bool.false_eq_true,ite_false] at hw ⊢
      rw [hq x (w-1) (by omega)]

end Rank2.Audit.Tree
