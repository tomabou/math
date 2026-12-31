import Rank2.Forest.BfsFile
import Rank2.Forest.Boolean

/-! Passing bounded indices to finite control by binary comparisons.
The decoder is independent of the actual output, including tie breaks. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {k lo u w : ℕ}

def depthBound (m : ℕ) := Nat.log 2 m + 1

def readNat (p : Code A Index) : ℕ → ℕ → Select A ℕ
  | 0, lo => .label lo
  | k+1, lo =>
    let mid := lo + 2^k
    .branch (.le (.number mid) p) (readNat p k mid) (readNat p k lo)

theorem readNat_ok {p : Code A Index} (hp : Meets (p.run (height g) x) u w 0)
    (hl : lo ≤ u) (hu : u < lo+2^k) :
    Selects g (readNat p k lo) x (fun v => v = u) (k*(w+3)) 0 := by
  induction k generalizing lo with
  | zero =>
    rw [readNat]
    refine Selects.label ?_
    simp at hu
    omega
  | succ k ih =>
    let mid := lo+2^k
    have ht : Meets ((Code.le (.number mid) p).run (height g) x)
        (decide (mid ≤ u)) (w+2) 0 := by
      simp only [Meets,Code.run,Run.bind,Run.step,hp.1]
      exact ⟨trivial,by have := hp.2.1; omega,by have := hp.2.2; omega⟩
    rw [readNat,Nat.succ_mul,Nat.add_comm (k*(w+3))]
    rw [pow_succ] at hu
    refine Selects.cond (v := k*(w+3)) (b := 0) ht ?_ ?_
    · intro h
      exact ih h (by omega)
    · intro h
      exact ih hl (lt_of_not_ge h)

def recoverNat (m : ℕ) (p : Code A Index) := readNat p (depthBound m) 0

theorem recoverNat_ok {p : Code A Index} (hp : Meets (p.run (height g) x) u w 0)
    (hu : u < m) :
    Selects g (recoverNat m p) x (fun v => v = u) (depthBound m*(w+3)) 0 := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  exact readNat_ok hp (Nat.zero_le _) (by rw [zero_add]; exact hu.trans ht)

def recoverSite (p : Code A (Site m)) : Select A (Fin m) :=
  (recoverNat m p.toNat).bind fun i =>
    if h : i < m then .label ⟨i,h⟩ else .fail

theorem recoverSite_ok {p : Code A (Site m)} {v : Fin m}
    (hp : Meets (p.run (height g) x) v w 0) :
    Selects g (recoverSite p) x (fun t => t = v) (depthBound m*(w+4)) 0 := by
  have h : Meets (p.toNat.run (height g) x) v.val (w+1) 0 := by
    simp only [Meets,Code.run,Run.bind,Run.step,hp.1]
    exact ⟨trivial, Nat.add_le_add_right hp.2.1 _,max_le hp.2.2 le_rfl⟩
  refine ((recoverNat_ok h v.isLt).bind (v := 0) (b := 0) ?_).weaken le_rfl le_rfl
  intro i hi
  subst i
  rw [dite_eq_left v.isLt]
  exact Selects.label rfl

end Device

end Rank2.Forest.Bfs
