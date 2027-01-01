import FastLDMI.Blocking.Pipe.Scalar.ProbeCell

/-! The tentative search halts on a live candidate, on exhaustion of the prefix, or on running out of credit. Setting the price to zero gives the full search. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

def seek (A : Readout n I K) (F : Finset (Fin n)) (u : Fin n) (m : ℕ) :
    ℕ → ℕ → Result (Find n)
  | 0,c => ⟨⟨0,c,none⟩,test1+produce 3⟩
  | k+1,c =>
    if ok : k < n then
      if c < m then ⟨⟨k+1,c,none⟩,3*test1+arith1+produce 3⟩
      else
        let t := A.check F u ⟨k,ok⟩
        let b := 3*test1+arith1+callWith 4+t.cost+test1
        if t.value then ⟨⟨k+1,c,some ⟨k,ok⟩⟩,b+produce 3⟩
        else
          let r := seek A F u m k (c-m)
          ⟨r.value,b+arith1+callWith 6+r.cost+produce 3⟩
    else ⟨⟨k+1,c,none⟩,2*test1+arith1+produce 3⟩

structure Search (A : Readout n I K) (F : Finset (Fin n)) (u : Fin n) (m k c : ℕ)
    (a : Find n) : Prop where
  before : a.pos ≤ k
  paid : c = m*(k-a.pos) + a.left
  covers : ∀ i, A.yes F u i → i.val < k → i.val < a.pos
  points : ∀ i, a.dest = some i → A.yes F u i ∧ a.pos = i.val + 1
  halted : a.dest = none → a.pos = 0 ∨ a.left < m

theorem search_ok (d : k ≤ n) : Search A F u m k c (seek A F u m k c).value := by
  induction k generalizing c with
  | zero => constructor <;> simp [seek]
  | succ k ih =>
    have ok : k < n := d
    rw [seek,dif_pos ok]
    split
    next t => constructor <;> simp [t]
    simp only
    split
    next t =>
      constructor
      · exact le_rfl
      · simp
      · intro i _ e;exact e
      · intro i h
        cases h
        exact ⟨(A.check_true ..).mp t,rfl⟩
      · simp
    next y =>
      have g := ih (Nat.le_of_lt ok) (c:=c-m)
      refine ⟨le_trans g.before (Nat.le_succ _),?_,?_,g.points,g.halted⟩
      · simp only
        rw [Nat.succ_sub g.before,Nat.mul_succ]
        have := g.paid
        omega
      · intro i z q
        refine g.covers i z (lt_of_le_of_ne (Nat.le_of_lt_succ q) ?_)
        intro p
        have h : i = ⟨k,ok⟩ := Fin.ext p
        subst i
        exact y ((A.check_true ..).mpr z)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
