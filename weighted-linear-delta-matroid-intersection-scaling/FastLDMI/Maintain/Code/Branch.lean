import FastLDMI.Maintain.Stage
import FastLDMI.Micro.Forest

/-! # Costed record operations for length changes -/
open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor.Code
open Polar Motion Star Micro Micro.Code
noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] [Fintype V]

abbrev Job (V K : Type) := (V → V) × Store V K × Decision V K × ℤ
abbrev Retain (V K : Type) := (V → K) × ℤ × Matrix V V K × V × Twig V K

def decrease (V K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 256 (fun x : ℤ × Twig V K => shorter x.1 x.2) := by
  let A := ℤ × Twig V K
  let r := right K ℤ (Twig V K)
  let y := input K (A × Payload V K)
  let w := y.last.first.sum y.first.first.sign
  let b := (w.pair y.last.last).use .fork
  let t := r.inspect r (r.fst (Leaves V K)) b
  refine (t.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  rintro ⟨u,m⟩
  cases m <;> rfl

def combineRow (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (128*(d.len+1)) (fun x : Retain V K × Payload V K =>
      Polar.combine x.1.2.2.2.1 x.2.2.1 x.1.1) := by
  let a := input K ((Retain V K × Payload V K) × V)
  let g := a.first.first.first
  let f := a.first.last.last.first
  let h := a.first.first.last.last.last.first
  let i := a.last
  let z := ((g.atIdx d i).sub ((h.index d i).branch (one K _) (zero K _))).add (f.atIdx d i)
  let r := tab d z
  refine (r.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  funext i
  change x.1.1 i - (if decide (x.1.2.2.2.1 = i) then 1 else 0) + x.2.2.1 i = _
  simp only [Polar.combine,Pi.add_apply,Pi.sub_apply,Star.delta,decide_eq_true_eq]

def increase (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(d.len+1)) (fun x : Retain V K =>
      longer x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let A := Retain V K
  let w := (input K A).last.last.last.last
  let l := input K (A × Leaves V K)
  let leaf := (l.first.last.last.first.pair l.last.last).use .leaf
  let v := input K (A × Payload V K)
  let k := v.last.first.sum v.first.last.first
  let next := (k.pair ((combineRow d K).pair v.last.last.last)).use .fork
  let t := w.inspect (.atom .point) leaf next
  refine (t.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  rintro ⟨f,u,L,h,c⟩
  cases c <;> rfl

end
end FastLDMI.Arbor.Code
