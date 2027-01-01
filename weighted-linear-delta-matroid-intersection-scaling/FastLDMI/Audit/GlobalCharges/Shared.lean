import FastLDMI.Execution.Number.Physical
import FastLDMI.Audit.CallTree.Selected

/-! # A single setup result supplies the service bank and the physical pages

The input-to-geometry equality is used only to identify public index
types. The bank is allocated from the actual sizes and settings returned
by the two interpreted programs. It is shared by both public views. -/

namespace FastLDMI.Audit.GlobalCharges
open Steps Global Numeric Numeric.Dynamic Reduction.Physical Envelope
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 220000

variable {n x y : ℕ} (P : Program) {K : Type} [Field K]

def buildBank [DecidableEq K] (d : Dimensions) (s : Margin.Settings)
    (h : d = dimensions (n,x,y)) (e : Margin.Chosen d.2.2 P.degree 300 s) :
    Bank d.2.1 d.1 K :=
  let a := numberShape h e
  let u := P.equipment K d.2.1 d.1 d.2.2 s.2.1 _ a
  P.controller a s u

def transportBank [DecidableEq K] {d : Dimensions} (h : d = dimensions (n,x,y))
    (b : Bank d.2.1 d.1 K) : Bank (rows (labels n x y)) (labels n x y) K :=
  Eq.mp (congrArg (fun i : Dimensions => Bank i.2.1 i.1 K) h) b

theorem bank_eq [DecidableEq K] {d : Dimensions} {s : Margin.Settings}
    (h : d = dimensions (n,x,y)) (e : Margin.Chosen d.2.2 P.degree 300 s)
    (r : s = (prepareDims P.degree n x y).out) :
    transportBank h (buildBank P d s h e) = P.selected K n x y := by
  subst d s
  rfl

/-- Both interfaces use one bank obtained from the sizing run.
Only one copy of the setup cost appears in the physical clock. -/
theorem shared {z : K → Bool} (test : LDMI.ZeroOracle z) (n x y : ℕ) :
    letI := test.equality
    let d := runSizing n x y
    let r := afterSizing P.degree d
    let h := (sizing_exact n x y).1
    let b := transportBank h (buildBank (K:=K) P d.value r.value h (returned_chosen P n x y))
    let g := (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos
    b = P.selected K n x y ∧
      Raw.package n x y g b = P.pages K n x y ∧
      ∀ (J : IntegerInput n x y K) s t, P.Physical test J s t ↔
        ∃ p, Reduction.Exec (Raw.package n x y g b).task J s p ∧
          t = (r.events ++ [Steps.Event.jump]).length + p := by
  letI := test.equality
  have v := bank_eq (K:=K) P (sizing_exact n x y).1 (returned_chosen P n x y)
    (preparation_exact P.degree n x y).1
  refine ⟨v,?_,?_⟩
  · rw [v,Program.pages_selected]
  · intro J s t
    rw [v,← Program.pages_selected,physical_number_iff,numberPhysical_iff,numberPages_eq]
    rfl

end
end FastLDMI.Audit.GlobalCharges
