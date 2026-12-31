import Rank2.Normal.Syntax

/-! Translate a field decision tree back to costed pseudocode. Every
operand is loaded from its location. The scalar resulting from any
arithmetic operation gets its own explicitly initialized table cell. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}


abbrev Branch (n p m d : ℕ) := Tree (Addr (Report n p m)) d

def finish (A : Wire) (r : Report n p m) : Code A (Both Index (Mask m)) :=
  .pair (.number r.1.val) (.tab fun i => .flag (r.2 i))

def emit : {d : ℕ} → Branch n p m d → {A : Wire} →
    Sources A d → Code A (Both Index (Mask m))
  | _, .ret r, _, _ => finish _ r
  | _, .literal c t, _, v =>
    .keep (.tab fun _ : Fin 1 => .lit c) (emit t (extend v))
  | _, .binary o i j t, _, v =>
    .keep (.tab fun _ : Fin 1 => .op o (v i) (v j)) (emit t (extend v))
  | _, .split i t f, _, v =>
    .cond (.isZero (v i)) (emit t v) (emit f v)

def restore (t : Program n p m) : Solver n p m := emit t (sources n p m)

theorem emit_simple (t : Branch n p m d) (v : Sources A d)
    (hv : ∀ i, Simple (cap n p m) (v i)) : Simple (cap n p m) (emit t v) := by
  have hu : 1 ≤ cap n p m := by unfold cap; omega
  induction t generalizing A with
  | ret r =>
    have h : r.1.val ≤ min n p := Nat.le_of_lt_succ r.1.isLt
    rw [emit,finish]
    exact .pair (.number (by unfold cap; omega))
      (.mask (by unfold cap; omega) fun _ => .flag _)
  | literal c t ih =>
    rw [emit]
    exact .keep (.cell (.lit _)) (ih _ (extend_simple hu hv))
  | binary o i j t ih =>
    rw [emit]
    exact .keep (.cell (.op o (hv i) (hv j))) (ih _ (extend_simple hu hv))
  | split i t f ht hf =>
    rw [emit]
    exact .test (hv i) (ht _ hv) (hf _ hv)

theorem restore_simple (t : Program n p m) : Simple (cap n p m) (restore t) :=
  emit_simple t _ fun _ => fetch_simple _

end Rank2.Normal
