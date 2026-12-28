import GMP.Time.Search.MiniKit

/-!
# Correctness of every query of the Boolean matrix table
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

variable {k a b i j : ℕ} {R S T : Rel} {t : Kit}

theorem Represents.congr (u : Represents k a R) (eq : ∀ i < k, ∀ j < k, R i j ↔ S i j) :
    Represents k a S :=
  ⟨u.small,fun i hi j hj => (u.read i hi j hj).trans (eq i hi j hj)⟩

theorem Represents.zero (k : ℕ) : Represents k 0 (fun _ _ => False) :=
  ⟨limit_pos k,by simp [denotes]⟩

theorem below_limit {a : ℕ} (ha : a < k) : a < limit k := by
  have pos : 0 < k := Nat.pos_of_ne_zero (by omega)
  have le : k ≤ width k := Nat.le_mul_of_pos_left _ pos
  exact (ha.trans_le le).trans (Nat.lt_two_pow_self)

theorem Kit.Valid.decode (v : Kit.Valid k t) (ha : a < limit k) (hb : b < limit k) :
    Encoded k a b (inspect (t,a,b)).1 := by
  simp only [inspect,Cost.bind,lin_eq,v.base]
  exact v.read a ha b hb

namespace Kit.Valid

variable (v : Kit.Valid k t)
include v

theorem both (u : Represents k a R) (w : Represents k b S) :
    Represents k (Mini.both (t,a,b)).1 (andR R S) :=
  (v.decode u.small w.small).boolean.first.matrix.congr
    fun i hi j hj => and_congr (u.read i hi j hj) (w.read i hi j hj)

theorem either (u : Represents k a R) (w : Represents k b S) :
    Represents k (Mini.either (t,a,b)).1 (orR R S) :=
  (v.decode u.small w.small).boolean.second.matrix.congr
    fun i hi j hj => or_congr (u.read i hi j hj) (w.read i hi j hj)

theorem exclude (u : Represents k a R) (w : Represents k b S) :
    Represents k (Mini.exclude (t,a,b)).1 (subR R S) :=
  (v.decode u.small w.small).boolean.third.matrix.congr
    fun i hi j hj => and_congr (u.read i hi j hj) (not_congr (w.read i hi j hj))

theorem times (u : Represents k a R) (w : Represents k b S) :
    Represents k (Mini.times (t,a,b)).1 (chain k R S) := by
  apply (v.decode u.small w.small).multiply.first.matrix.congr
  intro i hi j hj
  exact exists_congr fun p => and_congr_right fun hp =>
    and_congr (u.read i hi p hp) (w.read p hp j hj)

theorem reverse (u : Represents k a R) :
    Represents k (Mini.reverse (t,a)).1 (tr R) :=
  (v.decode u.small u.small).multiply.second.matrix.congr
    fun i hi j hj => u.read j hj i hi

theorem unit (a' : a < k) (b' : b < k) : Represents k (Mini.unit (t,a,b)).1 (dot a b) :=
  (v.decode (below_limit a') (below_limit b')).multiply.third.matrix

theorem strict : Represents k (Mini.strict t).1 less :=
  (v.decode (limit_pos k) (limit_pos k)).order.first.matrix

theorem step : Represents k (Mini.step t).1 succ :=
  (v.decode (limit_pos k) (limit_pos k)).order.second.matrix

theorem diag : Represents k (Mini.diag t).1 idem :=
  (v.decode (limit_pos k) (limit_pos k)).order.third.matrix

end Kit.Valid

theorem both_cost (x : Request) : (both x).2 = 6 := rfl
theorem either_cost (x : Request) : (either x).2 = 6 := rfl
theorem exclude_cost (x : Request) : (exclude x).2 = 6 := rfl
theorem times_cost (x : Request) : (times x).2 = 6 := rfl
theorem reverse_cost (x : Kit × ℕ) : (reverse x).2 = 6 := rfl
theorem unit_cost (x : Request) : (unit x).2 = 6 := rfl
theorem strict_cost (x : Kit) : (strict x).2 = 6 := rfl
theorem step_cost (x : Kit) : (step x).2 = 6 := rfl
theorem diag_cost (x : Kit) : (diag x).2 = 6 := rfl
theorem pick_cost (x : Kit × ℕ) : (pick x).2 = 15 := rfl

end GMP.Search.Mini

