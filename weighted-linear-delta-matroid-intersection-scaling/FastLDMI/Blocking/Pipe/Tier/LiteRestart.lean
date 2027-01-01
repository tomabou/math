import FastLDMI.Blocking.Pipe.Tier.LiteChecked

/-! Prefix tests and initialization, including cache clearance and prefix copying. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {code : Controller L₀ W₀ p}

variable {bill₁ bill₂ : Spool.Bill I}
    {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

theorem tally_bounds {out : MM.Result (ArrivalLog I D w₀.State)} {r : w₀.State}
    (z : Tallied W L₀ ∅ r win bill₁ n out) (g : Range w₀ L₀ limit bill bill₁ n)
    (e : 0 < limit) :
    out.value.answer = win ∧ out.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) out.value.ledger ∧
    out.cost ≤ perTest W limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨l,t,u,c⟩ := z
  have d := g.sends.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right g.gas _))
  have m := (Nat.le_div_iff_mul_le e).mpr d
  rw [u]
  refine ⟨rfl,empty_union _,⟨?_,?_,_,t.clean⟩,?_⟩
  · exact (Nat.le_add_left _ _).trans (t.size.trans g.gas)
  · rw [t.calls];exact d
  exact c.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add ((room L₀ bill₁ ∅).trans g.gas) (Nat.mul_le_mul_left _ m)) _))

def experiment (k : ℕ) (script : Script I K D k W w₀.stack) (limit budget : ℕ)
    (xs : List P) :=
  tour k limit (guard limit w₀.clock budget) script w₀.init xs ∅

theorem experiment_ok (g : Range w₀ L₀ limit bill bill₁ n) (e : 0 < limit)
    (h : totalGas L₀ limit w₀.clock bill ≤ budget)
    (r : Query w₀ L₀ limit xs win bill₁ n) (script : Script I K D L₀ W w₀.stack) :
    let x := experiment L₀ script limit budget xs
    x.value.answer = win ∧ x.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) x.value.ledger ∧
    x.cost ≤ perTest W limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨t,v⟩ := r
  exact tally_bounds (script.checked _ v (guard_ok g e h)) g e


def restart (axis : Axis I) (k : ℕ) (script : Script I K D k W w₀.stack) (limit budget : ℕ)
    (xs : List P) (i : ℕ) :=
  let t := invoke (freshCache K axis) ()
  let u := copyBefore i xs
  let v := tour k limit (guard limit w₀.clock budget) script w₀.init u.value t.value
  MM.Result.mk v.value (preparation+t.cost+u.cost+v.cost)


theorem restart_ok (axis : Axis I) (g : Range w₀ L₀ limit bill bill₁ n) (e : 0 < limit)
    (h : totalGas L₀ limit w₀.clock bill ≤ budget)
    (r : Query w₀ L₀ limit (xs.take index) win bill₁ n)
    (script : Script I K D L₀ W w₀.stack) :
    let x := restart axis L₀ script limit budget xs index
    x.value.answer = win ∧ x.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) x.value.ledger ∧
    x.cost ≤ runBound W axis.len xs.length limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨z,a,f,b⟩ := experiment_ok g e h r script
  have d := invoke_time (freshCache K axis) ()
  have y := copy_time xs index
  simp only [restart,copy_value,invoke_value]
  refine ⟨z,a,f,?_⟩
  unfold experiment at b
  have t : preparation = 14 := by decide
  rw [t,runBound]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

