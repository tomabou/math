import Rank2.IndexTree.Bank
/-! Scalar leaves use a single projective label, also for a zero row.
No distinguished element is required in an empty index set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}

def monoID (i : Fin n) : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
theorem monoID_eq (i j : Fin n) : monoID i = monoID j := rfl

def labels (n : ℕ) {A : Wire} : Code A (Ids n) := .tab fun i => .addr (monoID i)

omit [DecidableEq I] in
theorem labels_ok [DecidableEq K] {A : Wire} (g : Gauge K) (u : A K) (n : ℕ) :
    Cost g (labels n) u monoID (n*3) 0 := by
  simpa only [Fintype.card_fin] using!
    Cost.table (fun i : Fin n => Cost.addr g u (monoID i))

omit [DecidableEq I] in
theorem stamp_one (e : I) (hx : Stage.Bounded g h x) (he : ∀ i, x i = X i e) :
    Stamp g h X {e} (x,monoID) := by
  refine ⟨hx,⟨?_,?_⟩⟩
  · intro i
    simp [Subtype.forall,he]
  · intro i j c _
    simp [Subtype.forall,he,monoID_eq i j]

omit [DecidableEq I] in
theorem stamp_zero (hh : 2 ≤ h) (S : Finset I) :
    Stamp g h (0 : Matrix (Fin n) I K) S (0,monoID) := by
  refine ⟨fun _ => (height_zero g).trans hh,⟨?_,?_⟩⟩
  · intro i; simp
  · intro i j c _; simp [monoID_eq i j]

def count : Tree I → ℕ
  | .leaf _ | .null => 1
  | .fork t u => 1 + (t.count + u.count)

omit [DecidableEq I] in
theorem count_le (t : Tree I) : t.count + 1 ≤ 2*2^t.depth := by
  induction t with
  | null | leaf => simp [count,depth]
  | fork t r ht hr =>
    rw [count,depth,pow_succ]
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left t.depth r.depth)
    have hy := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right t.depth r.depth)
    omega

theorem count_build (I : Type) [DecidableEq I] [Fintype I] :
    (build I).count ≤ 4 * (1 + Fintype.card I) := by
  have h := (count_le (build I)).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (built I).2.2))
  unfold limit at h
  rw [pow_succ] at h
  by_cases he : Fintype.card I = 0
  · simp [he] at h; omega
  have := Nat.pow_log_le_self 2 he
  omega

end Tree
end Rank2.Keys

