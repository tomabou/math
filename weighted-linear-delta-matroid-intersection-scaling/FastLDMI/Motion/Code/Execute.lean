import FastLDMI.Motion.Code.Update

/-!
# Execution theorem for one simultaneous unit of motion

The output includes the complete list of possible pivot starts.
The transformed table and price vector are used only on the empty
list. Computing them unconditionally still fits the budget.
-/
open Matrix Sum Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Motion.Code
open Polar Star Scan Micro Micro.Code
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

abbrev Result (V K : Type) := Finset V × Decision V K × Matrix V V K × (V → ℤ)

def runStep (d : Axis V) (x : Block V K) : Result V K :=
  let p := decision d x
  (choices d x,p,p.outer x.2.1,p.next x.1 x.2.2.2 1)

def unitStep (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (181000*(d.len+1)^2) (runStep (V := V) (K := K) d) := by
  let A := Block V K × (Finset V × Decision V K)
  let v := input K A
  let p := v.last.last
  let u := v.first.pair p
  let a := u.seq (updateB d K)
  let q := (u.pair (small K A 1 (by decide))).seq (updateQ d K)
  let y := (inspect d K).bind (v.last.first.pair (p.pair (a.pair q)))
  exact y.cap (by simp only [Atom.time]; nlinarith)

def Correct (x : Block V K) (c : ℤ) (y : Result V K) :=
  (∀ i, i ∈ y.1 ↔ Pivotable x.1 (tight x.2.2.2 x.2.1) x.2.2.1 i) ∧
  (y.1 = ∅ →
    Plan x.1 x.2.1 x.2.2.1 x.2.2.2 c y.2.1 ∧
    y.2.2.1 = y.2.1.outer x.2.1 ∧
    y.2.2.2 = y.2.1.next x.1 x.2.2.2 1 ∧
    Alt y.2.2.1 ∧ Respects (-y.2.2.2) y.2.2.2 y.2.2.1)

theorem static_unit (d : Axis V) {x : Block V K} {c : ℤ}
    (e : Current x.1 x.2.1 x.2.2.1 x.2.2.2 c) (u : Respects (-x.2.2.2) x.2.2.2 x.2.1) :
    ∃! w : Result V K × ℕ, (unitStep d K).run x w.1 w.2 ∧
      w.2 ≤ 181000*(Fintype.card V+1)^2 ∧ Correct x c w.1 := by
  have n := mem_choices d (x := x) e.base
  refine ⟨(runStep d x,(unitStep d K).time x),⟨⟨rfl,rfl⟩,?_,n,?_⟩,fun w h =>
    Prod.ext h.1.1 h.1.2⟩
  · rw [← d.length_eq]; exact (unitStep d K).bounded _
  intro h
  have y : Stopped x.1 (tight x.2.2.2 x.2.1) x.2.2.1 := by
    intro i z
    have r : i ∈ choices d x := (n i).mpr z
    exact notMem_empty _ (h ▸ (show i ∈ (runStep d x).1 from r))
  have p := e.run u y (d.sum d)
  exact ⟨p,rfl,rfl,p.alt,p.feasible⟩

end
end FastLDMI.Motion.Code
