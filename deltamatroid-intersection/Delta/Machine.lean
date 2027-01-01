module

public import Delta.Batch

/-!
Public execution semantics. A batch of fair bits is indexed by trial,
element and bit position. Both control trees are finite.
One comparison of the measured size with a fixed threshold selects a
tree. The threshold depends only on the number of elements. No bound on
the input weights or infinite table of programs is needed.
-/
@[expose] public section

namespace Delta
open Accounting
noncomputable section

abbrev Bit (E : Type*) (t u : ℕ) := Fin u × E × Fin t
abbrev Tape (E : Type*) (t u : ℕ) := Bit E t u → Bool
abbrev Tree (E : Type*) (t u : ℕ) := Gate E (Bit E t u) (Arithmetic E)

structure Machine (E : Type*) (t u : ℕ) where
  threshold : ℕ
  recovery : Tree E t u
  exhaustive : Tree E t u

variable {E : Type} [Fintype E] [DecidableEq E] {F : Type*} [Field F] [DecidableEq F]
    {t u : ℕ}

def decodeBits (E : Type) (t u : ℕ) : Tape E t u ≃ Assign E (2^t) u :=
  let word : (Fin t → Bool) ≃ Fin (2^t) := Fintype.equivOfCardEq (by simp)
  let row := (Equiv.curry E (Fin t) Bool).trans ((Equiv.refl E).arrowCongr word)
  (Equiv.curry (Fin u) (E × Fin t) Bool).trans ((Equiv.refl (Fin u)).arrowCongr row)

theorem fair_card (E : Type) [Fintype E] [DecidableEq E] (t u : ℕ) :
    Fintype.card (Tape E t u) = 2^(u*(Fintype.card E*t)) := by
  simp [Tape,Bit]

def Tree.execute (p : Tree E t u) (I : Input E F) (x : Tape E t u) : Timed (Reply E) :=
  (p.run I.board x).bind fun c => (c.run I.data).bind (finish I.w)

namespace Machine

def select (M : Machine E t u) (L : ℕ) : Tree E t u :=
  if L ≤ M.threshold then M.recovery else M.exhaustive

def run (M : Machine E t u) (I : Input E F) (x : Tape E t u) : Timed (Reply E) :=
  if Fintype.card E = 0 then Timed.tick (some ∅)
  else (measure I.w).bind fun n => (Timed.tick (M.select n)).bind fun p => p.execute I x

theorem empty (M : Machine E t u) (I : Input E F) (x) (h : Fintype.card E = 0) :
    M.run I x = ⟨some ∅,1⟩ := by simp [run,Timed.tick,h]

theorem run_spec (M : Machine E t u) (I : Input E F) (x : Tape E t u) (hn : 0 < Fintype.card E) :
    (M.run I x).value = ((M.select I.size).execute I x).value ∧
    (M.run I x).cost ≤ 5*Fintype.card E + 4 + ((M.select I.size).execute I x).cost := by
  obtain ⟨v,b⟩ := measure_spec I
  simp only [run,hn.ne',↓reduceIte,Timed.bind,Timed.tick,v,true_and]
  omega

end Machine

def charge (r : Rate) (t u n L : ℕ) :=
  5*n + 4 + (8*L + 2*(u*(n*t)) +
    (budget r (2^t) t u n L + (2*n+4+(10*n+8)*(u*t))))

end
end Delta
