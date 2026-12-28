import GMP.Near.Tiny.Synthetic

/-!
# Every represented cell has the right comparison outcomes
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro

variable {x : Slots} {q : Packet} {k i t j : ℕ} {y : Bins.Feed} {z : Bins.Depot}

theorem Covers.same {d : Shape} {v t r j m : ℕ} (h : Covers d v t r j)
    (hm : m < unitSize d) : slot d v t j < slot d v t m ↔ r < slot d v t m :=
  ⟨fun lt => lt_of_not_ge (fun le => lt.not_ge (h.maximal m hm le)),h.here.trans_lt⟩

theorem Known.compare (h : Known k y z x) (w : Compressed k x q.2.1)
    (p : Positions x.1.1 x.1.2.1.1.2 x.2 q.1) (hi : i < Short.extent x.1.2.1.1.2 x.2)
    (hj : j < x.1.1.2) (ht : t < 4) (eq : t = (Bins.cut x.1.2.2 x.2 j).1) :
    let b := (Bins.cut x.1.2.2 x.2 j).2
    Bins.axis (synthetic k x (label (x.1.1,q,i))) t < b ↔
      Short.valueAt x.1.2.1.1.2 x.2 i t < b := by
  let r := Short.rankAt x.1.2.1.1.2 x.2 i t
  let m := coord (x.1.1,q,i) t
  let b := (Bins.cut x.1.2.2 x.2 j).2
  have cov : Covers x.1.1 q.2.1 t r m := by
    unfold m coord
    simp only [p.rank _ hi t ht]
    exact choose_spec _ _ _ _
  have valid : j+1 < unitSize x.1.1 := Nat.succ_lt_succ hj
  have test : slot x.1.1 q.2.1 t (j+1) = Short.answer k (x.1.2.1,x.2,t,b) := by
    rw [w.value t ht _ valid]
    simp only [ordinal,Nat.succ_ne_zero,ite_false,threshold,Nat.add_sub_cancel,eq,ite_true,b]
  have a := h.indexed.choose_spec.seek h.owner ht b
  have here := cov.here.trans_lt (h.chart.place h.owner hi ht).1
  dsimp only
  rw [synthetic_axis (x := x) (q := q) (i := i) k ht,coordinate,← w.value t ht _ cov.valid,
    ← a.cut _ here,← h.chart.compare h.owner hi ht a,← test]
  exact cov.same valid

end GMP.Near.Tiny
