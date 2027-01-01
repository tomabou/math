import FastLDMI.Blocking.Pipe.Tier.LiteOnline

/-! Erasure of wire predicates from a device and of every cable from a physical chain. Only concrete wire values remain. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

variable {p₀ p₁ : Port I K D}

variable {g₀ : Rig I K D α} {g₁ : Rig I K D β}

def Chip.plain (u : Chip I K α β) :
    Chip I K (Cable.bare I α.Wire) (Cable.bare I β.Wire) :=
  ⟨u.State,u.Note,u.bank,u.poll,u.take⟩

namespace Rig

def plain : {P : Type} → {α : Cable I P} → Rig I K D α → Rig I K D (Cable.bare I α.Wire)
  | _,_,.finish => .finish
  | _,_,.layer u k r => .layer u.plain k r.plain

def send : {P : Type} → {α : Cable I P} → (r : Rig I K D α) → r.State → r.plain.State
  | _,_,.finish,_ => ()
  | _,_,.layer _ _ r,s => (s.1,r.send s.2)

def accept : {P : Type} → {α : Cable I P} → (r : Rig I K D α) → r.plain.Reports → r.Reports
  | _,_,.finish,_ => ()
  | _,_,.layer _ _ r,s => (s.1,r.accept s.2)

end Rig

theorem plain_burst (l : ℕ) (u : Chip I K α β) (k : Receipt I K D β.Wire)
    (m : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : u.State) (xs : List α.Wire) :
    runBurst l u.plain k m n E s xs = runBurst l u k m n E s xs := by
  induction n using Nat.strong_induction_on generalizing E s xs with
  | h n ih =>
    cases n with
    | zero => rw [runBurst.eq_def,runBurst.eq_def]
    | succ n =>
      rw [runBurst.eq_def,runBurst.eq_def]
      dsimp only [Chip.plain]
      cases h : (u.poll m s).value.1 with
      | none =>
        cases xs with
        | nil => rfl
        | cons z ys =>
          dsimp only
          rw [←ih n (by omega)]
          rfl
      | some p =>
        obtain ⟨a,y⟩ := p
        dsimp only
        rw [←ih (n+1-checkout l E a) (by simp only [checkout];split_ifs <;> omega)]
        rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

