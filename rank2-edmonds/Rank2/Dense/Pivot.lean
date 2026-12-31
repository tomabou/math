import Rank2.Dense.Fixed
import Rank2.Dense.Table

/-! Worst case for the two dense pivot scans including impossible
paths. Previously read scalar indices are never used as field values. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code
variable {n p m r w b N : ℕ} {A B C : Wire}

structure Timed (N w : ℕ) (q : Code A B) : Prop where
  legal : Checked N q
  cost : q.longest ≤ w

namespace Timed

theorem pair {q : Code A B} {s : Code A C} (hq : Timed N w q) (hs : Timed N b s) :
    Timed N (w+b) (.pair q s) :=
  ⟨.pair hq.legal hs.legal,by rw [longest];exact Nat.add_le_add hq.cost hs.cost⟩

theorem seq {q : Code A B} {s : Code B C} (hq : Timed N w q) (hs : Timed N b s) :
    Timed N (w+b) (.seq q s) :=
  ⟨.seq hq.legal hs.legal,by rw [longest];exact Nat.add_le_add hq.cost hs.cost⟩

theorem tab (hr : r ≤ N) (hc : SingleCell B) {f : Fin r → Code A B}
    (hf : ∀ i, Timed N w (f i)) : Timed N (r*(w+2)) (.tab f) :=
  ⟨.build hr hc (fun i => (hf i).legal),tab_longest (fun i => (hf i).cost)⟩

theorem matrix (hn : n ≤ N) (hp : p ≤ N) {f : Fin n → Fin p → Code A Scalar}
    (hf : ∀ i j, Fixed N w (f i j)) : Timed N (matCost n p w) (Code.matrix f) :=
  tab hn .handle fun i => tab hp .scalar fun j =>
    ⟨.plain (hf i j).plain,(hf i j).cost⟩

end Timed

variable {f : Lookup n p} {k : Follow n p B}

theorem Scannable.steps (hf : Scannable N w f)
    (hk : ∀ d, Timed N b (k d)) (l : List (Fin n × Fin p)) :
    Timed N (l.length*(w+2)+b) (tryNext f k l) := by
  induction l with
  | nil => simpa [tryNext] using hk none
  | cons z l ih =>
    rw [tryNext]
    have ht := hf z.1 z.2
    refine ⟨.branch ht.plain ih.legal (hk _).legal,?_⟩
    rw [longest,longest,List.length_cons,Nat.succ_mul]
    have := ht.cost
    have := ih.cost
    have := (hk (some z)).cost
    omega

theorem Scannable.pivot (hf : Scannable N w f) (hk : ∀ d, Timed N b (k d)) :
    Timed N (n*p*(w+2)+b) (find f k) :=
  by simpa only [find,order_length] using hf.steps hk (order n p)

theorem timed_block (hn : n ≤ N) (hp : p ≤ N) (ht : 2 ≤ N) :
    Timed N (blockW n p) (splitBlock n p) :=
  (fixed_initial hn hp).pivot fun d => (fixed_reduced hn hp d).pivot fun e =>
    (Timed.matrix hn ht (fixed_U hn hp d e)).pair (Timed.matrix ht hp (fixed_V hn hp d e))

end Rank2.Audit.Dense
