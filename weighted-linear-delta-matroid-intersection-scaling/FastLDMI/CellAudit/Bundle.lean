import FastLDMI.CellAudit.Calls
import FastLDMI.Global.Spoke.Bundle
import FastLDMI.CellAudit.Use
import FastLDMI.Global.Spoke.Probe
import FastLDMI.Global.Press.Fast

/-! Complete user-visible matrix call and the two constant-cost leaf actions. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Spoke
open scoped Matrix
noncomputable section

variable {V W U K : Type}

variable [DecidableEq V]

theorem leaf (h i : V) (x : V → K) (b : V → Bool) :
    (instant V K x).time = 1 ∧ (writeLeaf h i b).time = 9 :=
  ⟨rfl,rfl⟩

theorem lift_time (a : Axis U) (e : U → V) (p : Engine U K) (x : V → K) :
    let g := Spoke.gather a e x
    let y := p g.val
    (Spoke.lift a e p x).time = 2+g.time+y.time+(Spoke.scatter a e x y.val).time := by
  simp only [Spoke.lift,bind_time]
  omega

theorem bundle_time [DecidableEq U] [Field K] (a : Axis U) (e : U → V) (k : U)
    (φ : U → K) (p : Engine U K) (l : List V) (o : V → Engine V K) (x : V → K) :
    let y := Spoke.lift a e (Spoke.shear a k φ) x
    let z := engineCalls o y.val l
    (bundle a e k φ p l o x).time = 2+y.time+z.2+(Spoke.lift a e p z.1).time := by
  simp only [bundle,Spoke.combine,Spoke.compose,bind_time,bind_val,engines]
  omega

end
end FastLDMI.CellAudit

/-! Projecting the two selector fields performs a fixed scan. The probe pays for the subsequent visits. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Slate Global.Finder Global.Spoke
open scoped Matrix
noncomputable section

variable {V W U K : Type}

theorem matrix_table (v : Axis V) (Z : V → Cell V K) :
    (project v Z Cell.matrix).val = (fun i => (Z i).matrix) ∧
    (project v Z Cell.matrix).time = 4+v.len*9 := by
  refine ⟨rfl,?_⟩
  simp only [project,Pulse.tab,bind_time,Pulse.read,ref_time,Axis.len]
  rw [fixedVisits (n:=5) (f:=fun _ : V => 3+1+1) (fun _ => rfl)]

theorem support_table (v : Axis V) (Z : V → Cell V K) :
    (project v Z Cell.support).val = (fun i => (Z i).support) ∧
    (project v Z Cell.support).time = 4+v.len*9 := by
  refine ⟨rfl,?_⟩
  simp only [project,Pulse.tab,bind_time,Pulse.read,ref_time,Axis.len]
  rw [fixedVisits (n:=5) (f:=fun _ : V => 3+1+1) (fun _ => rfl)]

theorem physical_time (v : Axis V) (a : Axis U) (e : U → V) (φ : V → K)
    (l : List V) (Z : V → Cell V K) :
    let y := Pulse.tab v (Pulse.read φ)
    let g := engineCalls (fun i => (Z i).matrix) y.val l
    (Spoke.physical v a e φ l Z).time =
      7+v.len*9+y.time+g.2+(Spoke.gather a e g.1).time := by
  simp only [Spoke.physical,bind_time,(matrix_table ..).1,(matrix_table ..).2,engines]
  omega

end
end FastLDMI.CellAudit

/-! Exact activation charges for a compiled engine, at construction and at application. -/

namespace FastLDMI.CellAudit
open Matrix Finset LDMI Global Pulse
open Global.Finder
open scoped Matrix
noncomputable section

variable {V W U K : Type}

variable [Field K]

theorem rows_time (v : Axis V) (k : V) (m : Heavy.Machine V K) (P : Press.Sparse V K)
    (η x : V → K) :
    let u := m.up x
    (Press.run v k m P η x).time = 10+u.time+
      (Pulse.tab v (Press.column P x u.val η (u.val.1 k))).time := by
  simp only [Press.run,bind_time,ref_time,ref_val,Pulse.read,Pulse.fst]
  omega

theorem fast_cost [DecidableEq V] (v : Axis V) (k : V) (s : Slots V) (q : V → ℤ) (l : ℤ)
    (m : Heavy.Machine V K) (g : V → K) :
    let P := Press.compileRows v s q m
    let o := m.up g
    let η := Press.calculate v k m l g o.val
    (Press.fast v k s q l m g).val = Press.run v k m P.val η.val ∧
    (Press.fast v k s q l m g).time = 6+P.time+o.time+η.time := by
  refine ⟨rfl,?_⟩
  simp only [Press.fast,Press.normalize,bind_time,bind_val,ref_time,ref_val]
  omega

end
end FastLDMI.CellAudit
