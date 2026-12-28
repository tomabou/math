import GMP.Near.Aggregate.Scene

/-!
# Amortized cost of an aggregate test

The `peak` term is taken at most once in each evaluation.
In particular no union height multiplies the length of the reply.
-/

namespace GMP.Near.Aggregate

open GMP.Cost

variable {Q V : Type} {h : Handler Q V} {J : Job Q V}

def Job.walk (J : Job Q V) (h : Handler Q V) (i : ℕ) :=
  step h i ((J.a.size,J.a),J.q)

theorem Job.walk_eq (J : Job Q V) (h : Handler Q V) (i : ℕ) (v : V) :
    let z := h.call ((J.q,J.record i),v)
    J.walk h i (v,0) = ((z.1,decide (0 < z.1.2)),z.2+5) := by
  simp only [walk,step,Cost.bind,Cost.read,record,Cost.lt,ret,Prod.mk.injEq,true_and]
  refine ⟨rfl,?_⟩
  omega

theorem Job.iterate (law : J.Law h) {n i : ℕ} (len : i+n = J.a.size)
    {v : V} (valid : J.valid v) :
    let z := untilFrom (J.walk h) n i (v,0)
    J.valid z.1.1 ∧ Union.Result (J.after i) z.1.2 ∧
      z.2+J.bank z.1.1 ≤ J.bank v+n*(J.fee+8)+1+J.cost z.1.2 := by
  induction n generalizing i v with
  | zero =>
    simp only [untilFrom,Nat.zero_mul,Nat.add_zero,Union.Result,ite_true,cost]
    exact ⟨valid,fun _ ⟨j,le,lt,_⟩ => by omega,by omega⟩
  | succ n ih =>
    have lt : i < J.a.size := by omega
    obtain ⟨next,result,time⟩ := law _ (Job.read lt) v valid
    rw [untilFrom,J.walk_eq]
    generalize h.call ((J.q,J.record i),v) = z at next result time ⊢
    obtain ⟨⟨w,r⟩,cost⟩ := z
    dsimp only at next result time
    cases r with
    | zero =>
      simp only [Union.Result,Job.cost,ite_true,Nat.add_zero] at result time
      obtain ⟨last,answer,pay⟩ := ih (i := i+1) (by omega) next
      simp only [decide_false,Nat.lt_irrefl,Bool.false_eq_true,ite_false,Job.omit result]
      refine ⟨last,answer,?_⟩
      rw [Nat.succ_mul]
      omega
    | succ r =>
      simp only [Nat.succ_pos,decide_true,ite_true]
      refine ⟨next,Job.found lt (Nat.succ_pos r) result,?_⟩
      rw [Nat.succ_mul]
      omega

theorem run_spec (law : J.Law h) {v : V} (valid : J.valid v) :
    let z := run h ((J.a,J.q),v)
    J.valid z.1.1 ∧ Union.Result J.somewhere z.1.2 ∧
      z.2+J.bank z.1.1 ≤ J.bank v+J.a.size*(J.fee+8)+3+J.cost z.1.2 := by
  obtain ⟨last,answer,pay⟩ := Job.iterate law (Nat.zero_add J.a.size) valid
  rw [Job.all] at answer
  refine ⟨last,answer,?_⟩
  simp only [run,Cost.bind,Cost.size,repeatUntil]
  unfold Job.walk at pay
  omega

end GMP.Near.Aggregate
