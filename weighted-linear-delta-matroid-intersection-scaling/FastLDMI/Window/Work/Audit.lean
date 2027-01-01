import FastLDMI.Window.Work.Delta

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}

/-! # Charging a single job

Weights A and B bound the notification list and the cost of a restart.
Keeping them fixed through several calls lets the accounting telescope.
-/

structure Operating (M : Model D) (q : V → ℤ) (c : ℤ) (p : Keys V)
    (P R : Finset V) (s : State V K) (d : Desk V K) : Prop where
  context : Context M q c p s
  program : d.Plays D s R p
  region : Region D s P R

structure Load (Q : Agenda V) (D : Data V K) (P R : Finset V) (A B : ℕ) : Prop where
  good : Q.Good D.hub P R
  small : Q.assist.length ≤ A
  total : Fintype.card V + Q.jobs.length ≤ B

def unit (κ : ℕ) := 1000*(κ+1)

def rate (q : V → ℤ) (s t : State V K) (A B : ℕ) :=
  2*(stock s A B - stock t A B) + ((pairs q t).card - (pairs q s).card)

structure Progress (q : V → ℤ) (s t : State V K) (A B : ℕ) : Prop where
  potential : stock t A B ≤ stock s A B
  more : (pairs q s).card ≤ (pairs q t).card

namespace Progress

omit [Field K] in
theorem same (q : V → ℤ) (s : State V K) (A B : ℕ) : Progress q s s A B := ⟨le_rfl,le_rfl⟩

omit [Field K] in
theorem chain {r : State V K} (a : Progress q s t A B) (b : Progress q t r A B) :
    Progress q s r A B ∧ rate q s r A B = rate q s t A B + rate q t r A B := by
  refine ⟨⟨b.potential.trans a.potential,a.more.trans b.more⟩,?_⟩
  obtain ⟨x,y⟩ := a
  obtain ⟨i,j⟩ := b
  unfold rate
  omega

end Progress

def Checked [DecidableEq K] (M : Model D) (q : V → ℤ) (c : ℤ) (p : Keys V)
    (P R : Finset V) (s : State V K) (l : List V) (A B κ cost : ℕ) :
    Option (Desk V K × List V) → Prop
  | none => Pending D s P l ∧ cost+50 ≤ unit κ
  | some z => ∃ t,
    s.Next D (some t) ∧ Operating M q c p P R t z.1 ∧ Pending D t P z.2 ∧
      Progress q s t A B ∧ z.2.length ≤ l.length + rate q s t A B ∧
      cost+50 ≤ unit κ * (1 + l.length + rate q s t A B - z.2.length)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem minimum (κ : ℕ) : 1000 ≤ unit κ := by unfold unit; omega

omit [Fintype V] [DecidableEq V] [Field K] in
theorem bill {c r x y k : ℕ} (u : y+k ≤ x+r)
    (v : c+50 ≤ unit κ*(k+1)) : y ≤ x+r ∧ c+50 ≤ unit κ*(1+x+r-y) :=
  ⟨by omega,v.trans (Nat.mul_le_mul_left _ (by omega))⟩

end
end FastLDMI.Gliding
