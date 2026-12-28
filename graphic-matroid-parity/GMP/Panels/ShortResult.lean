import GMP.Panels.Changed
import GMP.Panels.FlightStep

/-!
# Result and accumulated work of the current descent

If no main witness was recorded then the potential has already
reserved the entire cost of the interrupted descent and the outer
loop's fixed overhead.
-/

namespace GMP.Panels.Short.Protocol

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {q : Directory S}
  {L : Guide B} {C : Catalog q n} {H : Tools S} {I : Inspect S}
  (P : Protocol L C H I)
  {u : Front (Fin n)} {i j x y : Fin n} {s t : Desk S} {a : Buffer}

/-- A successful result exhibits a complete main route. Otherwise a
strictly smaller restart rank and a charge reduction are both required. -/
def Result (x y : Fin n) (space rank budget : ℕ) (z : Run (Flight S)) : Prop :=
  ∃ v, Fits C v z.1.1.2 ∧ B.Accurate v ∧ z.1.2.size = space ∧
    (if z.1.1.1.2.1 then Reports B x y z.1.2 true else P.rank v z.1.1.2 < rank) ∧
    z.2 + fund C v z.1.1.2 + (if z.1.1.1.2.1 then 0 else C.price+80) ≤ budget

variable {P} {cost rankStart budget : ℕ}

theorem Changed.stopped (change : P.Changed u s t cost)
    (a : Buffer) (x y : Fin n) (k : Keys) (issue : Issue) (extra : ℕ)
    (less : P.rank u s ≤ rankStart) (paid : extra + fund C u s ≤ budget) :
    P.Result x y a.size rankStart budget ((((k,false,issue),t),a),extra+cost) := by
  obtain ⟨v,ok,acc,drop,spent⟩ := change.result
  refine ⟨v,ok,acc,rfl,drop.trans_le less,?_⟩
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem Result.prepend {a b space : ℕ} {r : Run (Flight S)} (next : P.Result x y space a b r)
    (less : a ≤ rankStart) (paid : cost+b ≤ budget) :
    P.Result x y space rankStart budget (r.1,cost+r.2) := by
  obtain ⟨v,ok,acc,size,out,spent⟩ := next
  refine ⟨v,ok,acc,size,?_,?_⟩
  · dsimp only
    split at out <;> rename_i c <;> simp only [c,Bool.false_eq_true,ite_true,ite_false]
    · exact out
    · exact out.trans_le less
  · dsimp only
    omega

theorem result_base (fit : Fits C u s) (acc : B.Accurate u) {m : Bool × Issue}
    (task : Mission L u a x y i j m) (old : m.1 = false → P.unresolved s.1 m.2)
    (src : B.level i = 0) (fuel index : ℕ) :
    P.Result x y a.size (P.rank u s) (fund C u s + (P.unit+13))
      (runFrom q H I 0 (i.val,j.val) m s a (fuel+1) index) := by
  obtain ⟨flag,t⟩ := m
  have finish := task.finish acc src
  cases flag with
  | false =>
    have update := P.repaired fit acc (old rfl) finish
    rw [run_repair]
    rw [Nat.add_comm (H.repair.run (s.1,t)).2 5]
    refine update.stopped a x y _ t 5 le_rfl ?_
    omega
  | true =>
    rw [run_success]
    refine ⟨u,fit,acc,rfl,finish,?_⟩
    simp only [ite_true]
    omega

theorem result_probe (P : Protocol L C H I)
    (charge : cost + C.credit u t.1 ≤ C.credit u s.1 + P.unit) :
    cost + 13 + fund C u t ≤ fund C u s + (P.unit+13) := by
  unfold fund potential
  omega

end GMP.Panels.Short.Protocol
