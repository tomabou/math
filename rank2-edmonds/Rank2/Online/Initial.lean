import Rank2.Online.Tab
import Rank2.Online.Access

/-!
Some implementations pass a finite index dictionary in addition to
the operational Listing. Even an eager generation of the underlying
finite interval or attached list can be paid for explicitly. The
extra run tariff is independent of the field and changes no values.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Online
variable {I J K : Type} {A B : Wire} {N n w u a b c d : ℕ}

def indexCost (n : ℕ) := 256*(n+1)

theorem index_rate (hn : n ≤ w) (N : ℕ) : indexCost n ≤ (w+1)*rate N := by
  rw [indexCost,Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.add_le_add_right hn _)
    ((by decide : 256 ≤ 16384).trans (rate_large _))

theorem list_extra (hn : n ≤ w) :
    listCost d w + indexCost n ≤ listCost (d+1) w := by
  have hp : 256 ≤ 512 * limit w := by unfold limit;omega
  rw [listCost,listCost,Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul hp (Nat.add_le_add_right hn _)) _

theorem Credit.indices (h : Credit N c a w u) (hn : n ≤ w) :
    Credit N (c+1) (a+1) w (u+indexCost n) := by
  unfold Credit
  apply (Nat.add_le_add h (index_rate hn (N+w))).trans
  rw [← Nat.add_mul,Nat.add_mul c 1,one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

@[macro_inline] def EC.indices {p : Code A B} (e : EC p c a) (n : ℕ)
    (h : ∀ {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (x : A K),
      n ≤ (p.run g x).work) :
    EC p (c+1) (a+1) where
  run g x := tick (e.run g x) (indexCost n)
  ok := by
    intro K _ _ N g x y hx
    have hu := e.ok g hx
    exact ⟨hu.rep,hu.peak,hu.paid.indices (h g y)⟩
  same := fun g f x => (e.same g f x).tick _

variable [Fintype I] [Address I] [Listing I]

/-- The initial ordinal table also pays for a separate enumeration of
its row indices. This handles the empty table with the same tariff. -/
@[macro_inline] def EC.firstTab {p : I → Code A B} (n : ℕ) (hn : n = Fintype.card I)
    (e : ∀ i, EC (p i) c a) (hc : a+Listing.fee I+2 ≤ c) :
    EC (Code.tab p) c (Listing.fee I+2) where
  run g x := tick (Listing.collect fun i => (e i).run g x) (indexCost n)
  ok := by
    intro K _ _ N g x y hx
    have hv := collect_sim (fun i => (e i).ok g hx) (by omega)
    refine ⟨hv.rep,hv.peak,?_⟩
    apply Credit.tab (fun i => ((e i).ok g hx).paid) (by omega)
    exact (Nat.add_le_add_right (Listing.collect_work _) (indexCost n)).trans
      (by rw [Nat.add_assoc];exact Nat.add_le_add_left (list_extra hn.le) _)
  same := fun g f x => (Listing.same (fun i => (e i).same g f x)).tick _

end Rank2.Online

