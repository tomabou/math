import FastLDMI.Blocking.Pipe.Scalar.GateFlow

/-! The reverse flow charges the original vertex accounts, preserving remaining credit at vertices when a temporary parent is erased. -/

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

theorem Balanced.total (a : Balanced links h p f) :
    volume univ h = volume univ p + roots links f univ := by
  have y := local_sum (f:=f) (links:=links)
    (S:=univ) (fun _ _ _ _ => mem_univ _)
  have e : volume univ h + (∑ j,flow links f univ j) = volume univ p + volume univ f := by
    simp only [volume,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => a i)
  omega

def zeroRoot (l : Links n) (f : CursorMap n) := ∀ i, l i = none → f i = 0

theorem zeroRoot.eq (d : zeroRoot links f) (s : Finset (Fin n)) :
    roots links f s = 0 := by
  apply sum_eq_zero
  intro i _
  split
  · exact d _ ‹_›
  rfl

def Funded (l : Links n) (h p f : CursorMap n) :=
  (∀ i, f i ≤ h i) ∧ ∃ x, zeroRoot l x ∧
    Balanced l (fun i => h i - f i) p x

theorem Funded.cut (a : Funded links h p f) (d : closed links S) :
    volume S h ≤ volume S p + volume S f := by
  obtain ⟨e,x,t,y⟩ := a
  have z := y.cut d
  rw [t.eq,Nat.add_zero] at z
  refine le_trans ?_ (Nat.add_le_add_right z _)
  simp only [volume,←sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun i _ => (Nat.sub_add_cancel (e i)).symm))

theorem Funded.total (a : Funded links h p f) :
    volume univ h = volume univ p + volume univ f := by
  obtain ⟨e,x,t,y⟩ := a
  have z := y.total
  rw [t.eq,Nat.add_zero] at z
  rw [← z]
  simp only [volume,←sum_add_distrib]
  exact sum_congr rfl (fun i _ => (Nat.sub_add_cancel (e i)).symm)

structure Refund (n : ℕ) where
  need : CursorMap n
  moved : CursorMap n
  left : CursorMap n

def nextTake (l : Links n) (f : CursorMap n) (r : Refund n) (i : Fin n) :=
  match l i with
  | none => 0
  | some j => min (r.need j) (f i)

def defect (h p x : CursorMap n) (i : Fin n) := p i + x i - h i

structure Open (l : Links n) (h p f : CursorMap n) (s : Finset (Fin n)) 
    (r : Refund n) : Prop where
  receipt : ∀ i ∈ s, r.moved i ≤ f i
  restricted : ∀ i ∈ s, l i = none → r.moved i = 0
  remaining : ∀ i ∈ s, r.left i = h i - (p i + r.moved i)
  demand : ∀ i ∈ s, r.need i = defect h p r.moved i - flow l f s i
  sent : ∀ i ∈ s, r.need i + flow l r.moved s i = defect h p r.moved i

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
