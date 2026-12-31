import Rank2.Internal.PeelRoute
import Rank2.Large.Interface

/-!
# Reading the label of an address

A continuation needing a static index can get one from a dynamic
wire via a fixed-depth binary tree. The work includes every comparison,
including the work of rereading the original wire at each level.
-/
set_option autoImplicit false
namespace Rank2.Peel.Dispatch
open Internal Large Large.Flow
variable {n i d b w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {W : Wire} {x : W K} {g : Gauge K}

def lookup (p : Code W Index) : ℕ → ℕ → Flow W W ℕ
  | 0, b => ret b
  | d+1, b =>
    test (.le (.number (b+2^d)) p) (lookup p d (b+2^d)) (lookup p d b)

theorem lookup_ok {p : Code W Index} (hp : Cost g p x i w h) (hi : b ≤ i) (hj : i < b+2^d) :
    Holds (lookup p d b) (height g) x x i (d*(w+3)) h := by
  induction d generalizing b with
  | zero =>
    rw [lookup,show i = b by rw [pow_zero] at hj;omega]
    exact (ret_spec ..).weaken (by omega) (by omega)
  | succ d ih =>
    rw [lookup,Nat.succ_mul]
    rw [pow_succ] at hj
    have ht := (Cost.number g x (b+2^d)).le hp
    by_cases hm : b+2^d ≤ i
    · have hf := ht.flag true (by simp [hm])
      exact (test_yes hf.run (ih hm (by omega))).weaken (by omega) (by omega)
    have hf := ht.flag false (by simp [hm])
    exact (test_no hf.run (ih hi (by omega))).weaken (by omega) (by omega)

def index (o : Fin n) (d : ℕ) (p : Code W (Machine.Vertex n)) : Flow W W (Fin n) :=
  (lookup (.toNat p) d 0).map (State.addr o)

theorem index_ok {p : Code W (Machine.Vertex n)} {a : Fin n} (o : Fin n)
    (hp : Cost g p x a w h) (hn : n ≤ 2^d) :
    Holds (index o d p) (height g) x x a (d*(w+4)) h := by
  have hc := (lookup_ok hp.index (Nat.zero_le a.val) (d:=d)
    (by have := a.isLt;omega)).map (State.addr o)
  rw [State.addr_eq (i:=a) rfl] at hc
  exact hc

end Rank2.Peel.Dispatch
