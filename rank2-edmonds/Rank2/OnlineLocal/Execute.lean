import Rank2.OnlineLocal.Launch

/-! Absorb the initial live set, column traversal, and the k²
pass budgets into the mandatory construction of the cache. The
empty instance also has a real cache slot. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Launch
open Online Local Local.Improve
variable {d m k n p : ℕ}

theorem together {A B C : Wire} {r s t : ℕ} {u : Code A B} {v : Code (Both A B) C}
    (hu : EC.Pays u r) (hv : EC.Pays v s) (ht : t ≤ r+s) : EC.Pays (.keep u v) t := by
  intro K _ _ h x
  rw [Code.run,Run.bind_work]
  exact ht.trans (Nat.add_le_add (hu K h x) (hv K h _))

theorem cache_cost (W : Wire) (m k : ℕ) :
    EC.Pays (History.Shelf.start W k (7*m)) (2*m+k^2+1) := by
  unfold History.Shelf.start
  have ha : k^2 ≤ width k := by
    by_cases hk : 0 < k
    · unfold width
      have := Nat.pow_le_pow_right hk (show 2 ≤ 4 by decide)
      omega
    · have : k=0 := by omega
      simp [width,this]
  refine together (EC.Pays.left (EC.Pays.tab _) _) (EC.Pays.tab _) ?_
  change 2*m+k^2+1 ≤ Fintype.card (Fin (width k)) + Fintype.card (Fin (7*m+1))
  rw [Fintype.card_fin,Fintype.card_fin]
  omega

theorem program_cost (a : Gear d m k) (n p : ℕ) :
    EC.Pays (program a n p) (2*m+k^2+1) := by
  unfold program compute Forest.Flow.bind Forest.Flow.retain Forest.Flow.save Improve.scan
    Forest.Flow.after setup
  apply EC.Pays.last
  apply EC.Pays.last
  apply EC.Pays.first
  apply EC.Pays.right
  apply EC.Pays.last
  apply EC.Pays.right
  apply EC.Pays.right
  exact cache_cost _ m k

def allowance (m b : ℕ) := 5*toll m + Session.overhead m b + price m + 2*b + 1600

theorem overhead_cost (m k p b : ℕ) (hp : p ≤ 4*Rank2.width m) :
    extra m k p b ≤ allowance m b * (2*m+k^2+1) := by
  unfold extra setupExtra allowance Rank2.width at *
  rw [Nat.mul_succ _ (2*m+k^2), Nat.mul_add _ (2*m), Nat.mul_comm _ (2*m), Nat.mul_comm _ (k^2)]
  have h : 2*m*(toll m+16+852) ≤
      2*m*(5*toll m+Session.overhead m b+price m+2*b+1600) :=
    Nat.mul_le_mul_left _ (by omega)
  have g : k^2*Session.overhead m b ≤
      k^2*(5*toll m+Session.overhead m b+price m+2*b+1600) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add _ (toll m+16)] at h
  omega

def priceCode (m k c b : ℕ) := fee m k c b + allowance m b

def run {c b : ℕ} (e : Machine d m k c b) (n p : ℕ) (hp : p ≤ 4*Rank2.width m) :
    EC (program e.gear n p) (priceCode m k c b) 0 :=
  (raw e n p).transfer (program_cost e.gear n p) (Nat.le_add_right ..)
    (by unfold priceCode;rw [Nat.add_sub_cancel_left,Nat.add_zero];exact overhead_cost _ _ _ _ hp)

end Rank2.OnlineLocal.Launch
