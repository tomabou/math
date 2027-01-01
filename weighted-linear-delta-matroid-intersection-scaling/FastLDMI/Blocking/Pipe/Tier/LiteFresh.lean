import FastLDMI.Blocking.Pipe.Tier.LiteDecision

/-! The final cache and ledger coincide even on unsuccessful bids. -/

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

open Numeric

theorem pump_stored (l : ℕ) (code : Controller l W₀ p) (recpt : Receipt I K D Q) (fuel : ℕ)
    (C : Finset I) (s : R) (xs : List P) :
    let d := (pump l code recpt fuel C s xs).value
    ∃ b, Stored C b d.request ∧ d.cache = b.stock C := by
  induction fuel using Nat.strong_induction_on generalizing C s xs with
  | h n ih =>
    cases n with
    | zero => rw [pump];exact ⟨_,Stored.empty _,(Bill.stock_empty _).symm⟩
    | succ n =>
      rw [pump.eq_def]
      dsimp only
      split
      next h =>
        cases xs with
        | nil => exact ⟨_,Stored.empty _,(Bill.stock_empty _).symm⟩
        | cons x xs => exact ih n (Nat.lt_succ_self n) _ _ _
      next e y h =>
        have v := ih (n+1-checkout l C e) (by have := checkout_pos l C e;omega)
          (register C e.column) y xs
        rw [register_eq] at v ⊢
        obtain ⟨b,t,r⟩ := v
        exact ⟨_,Stored.add (recpt:=recpt) t,by simpa only [Delivery.post,Bill.stock_join] using r⟩


theorem tour_fresh (l cap fuel : ℕ) {τ : Tower I P R}
    (script : Script I K D l W τ) (s : R) (xs : List P) (C : Finset I) :
    let z := (tour l cap fuel script s xs C).value
    Ledger.Fresh C z.ledger z.cache := by
  induction fuel generalizing P R C with
  | zero =>
    cases script with
    | finish => exact .done
    | layer => exact .done
  | succ n ih =>
    cases script with
    | finish => exact .done
    | @layer _ _ _ _ _ _ _ g label k child =>
      let a := pump l k label cap C s.1 xs
      let b := tour l cap n child s.2 a.value.sent a.value.cache
      have m := ih child s.2 a.value.sent a.value.cache
      obtain ⟨v,h,e⟩ := pump_stored l k label cap C s.1 xs
      have p := Numeric.advance h
      change Ledger.Fresh a.value.cache b.value.ledger b.value.cache at m
      have q : C ∪ a.value.request.columns.toFinset = a.value.cache := p.2.trans e.symm
      have m' := m
      rw [←q] at m'
      rw [tour]
      dsimp only
      split
      · exact .send h.simple p.1 m' .done
      exact .send h.simple p.1 m' (ih (.layer g label k child)
        (a.value.state,b.value.state) a.value.rest b.value.cache)


theorem last_trial (axis : Axis I) {w₀ : Assembly I P}
    (script : Script I K D L₀ W w₀.stack) (limit budget : ℕ) (xs : List P) :
    FreshFinal (decidePrefix axis L₀ script limit budget xs).value := by
  simp only [FreshFinal,decidePrefix,restart,invoke_value]
  exact ⟨_,_,rfl,tour_fresh _ _ _ _ _ _ _⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

