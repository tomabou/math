import Rank2.OnlineFast.Scalar

/-! The depth and the current length are passed separately to the
interpreter. At each recursive call the next length costs one division. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast
variable {k d t m n l : ℕ}

def span (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => k*span k j

theorem span_pow (k t : ℕ) : span k t = k^t := by
  induction t with
  | zero => simp [span]
  | succ j ih => rw [span,ih,pow_succ']

noncomputable def tower (k : ℕ) : (t : ℕ) → MulProc k (span k t)
  | 0 => leaf k
  | t+1 => layer (tower k t)

def retag (h : n = m) (p : MulProc k n) : MulProc k m := h ▸ p

@[macro_inline] def retagEC {p : MulProc k n} (h : n = m) (x : EC p 128 8) :
    EC (retag h p) 128 8 := by
  subst m
  exact x

theorem rise (p : MulProc k n) (h : n = m) (q : k*m = l) (r : k*n = l) :
    retag q (layer (retag h p)) = retag r (layer p) := by
  subst m l
  rfl

theorem predecessor (hk : 2 ≤ k) (e : span k (t+1) = m) :
    span k t = m/k := by
  rw [← e,span,Nat.mul_div_cancel_left _ (by omega)]

def towerEC (k t : ℕ) (hk : 2 ≤ k) :
    ∀ m, (e : span k t=m) → EC (retag e (tower k t)) 128 8 :=
  descend (P:=fun i => ∀ m, (e : span k i=m) → EC (retag e (tower k i)) 128 8)
    (fun _ m e => retagEC (show 1=m from e) (first k))
    (fun i ih m e => by
      let j := m/k
      have hj : span k i=j := predecessor hk e
      have h : k*j=m := (congrArg (k*·) hj).symm.trans e
      have h' : k*span k i = m := e
      exact (retagEC h (node (ih () j hj))).adjust (rise (tower k i) hj h h')) t

end Rank2.OnlineFast

