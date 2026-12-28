import GMP.Capped.Laws
import GMP.Outer.Terminal

/-!
# Long calls

The adapter leaves the search procedure unchanged. The same
uniform coefficient also includes the table-adapter overhead.
-/

namespace GMP.Capped

open GMP.Driver GMP.Cost UMP
open GMP.Outer (Backend board response factor one_search rate_long Priced fuel_eq)

variable {n m c f : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)} {p : Backend}
variable {s : Selection m}

private theorem end_budget {a b : ℕ} {R : ℝ} (one : 1 ≤ R) (hc : 0 ≤ C)
    (time : (a : ℝ) ≤ C * R) (e : b ≤ 3) :
    ((a+b : ℕ) : ℝ) ≤ factor (C+9) * R :=
  (Outer.end_budget one hc time e).trans
    (mul_le_mul_of_nonneg_right (by unfold factor; linarith) (zero_le_one.trans one))

theorem Laws.terminalFrom (h : Laws p G c C)
    (hs : Lower G.matrix s (Nat.sqrt n + 1)) (room : n < 2 * (s.card + f)) (i : ℕ) :
    let z := untilFrom (fun _ => p.next.run) f i (board G s)
    ∃ ts t work last, Route G.matrix s ts t ∧ z.1 = board G t ∧ z.2 = work+last ∧
      Priced n m c (factor (C+9)) (Log.terminal s ts) work ∧
      (last : ℝ) ≤ factor (C+9) * Time.search n m n := by
  induction f generalizing s i with
  | zero =>
    have := hs.feasible.bound
    omega
  | succ f ih =>
    obtain ⟨r,ok,answer,cost⟩ := h.next s hs
    rw [untilFrom,answer]
    cases r with
    | none =>
      simp only [response,ite_true]
      refine ⟨[],s,0,_,.halt hs.feasible ok,rfl,(Nat.zero_add _).symm,Priced.nil,?_⟩
      exact end_budget (one_search h.vertices h.labels _) h.nonnegative cost (by decide)
    | some t =>
      change Shortest G.matrix s t at ok
      have long := hs.length t ok.1
      have after : Lower G.matrix t (Nat.sqrt n + 1) :=
        ⟨ok.1.1,fun _ hg => long.trans (UMP.nondecreasing hs.feasible ok hg)⟩
      have enough : n < 2 * (t.card + f) := by rw [ok.1.2]; omega
      obtain ⟨ts,u,work,last,route,out,eq,paid,price⟩ := ih after enough (i+1)
      simp only [response,Bool.false_eq_true,ite_false]
      refine ⟨t::ts,u,(p.next.run (board G s)).2 + 3 + work,last,
        .advance hs.feasible ok route,out,?_,?_,price⟩
      · rw [eq,Nat.add_assoc _ work last]
      · rw [Log.terminal]
        have length := ok.1.le_rank hs.feasible
        apply paid.cons (ℓ := distance s t) (by omega) (by omega)
        rw [rate_long h.vertices (Outer.above_sqrt long),List.length_singleton,Nat.cast_one,mul_one]
        exact end_budget (one_search h.vertices h.labels _) h.nonnegative cost (by decide)

theorem Laws.terminal (h : Laws p G c C)
    (hs : Lower G.matrix s (Nat.sqrt n + 1)) :
    let z := Outer.terminal p (board G s)
    ∃ ts t work last, Route G.matrix s ts t ∧ z.1 = board G t ∧ z.2 = 4+work+last ∧
      Priced n m c (factor (C+9)) (Log.terminal s ts) work ∧
      (last : ℝ) ≤ factor (C+9) * Time.search n m n := by
  obtain ⟨ts,t,work,last,route,out,eq,paid,price⟩ :=
    h.terminalFrom hs (f := n/2+1) (by omega) 0
  rw [Outer.terminal,Cost.bind,show (board G s).1.1 = n from rfl,fuel_eq]
  refine ⟨ts,t,work,last,route,out,?_,paid,price⟩
  simp only [repeatUntil,eq]
  omega

end GMP.Capped
