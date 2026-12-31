import NR53.GrowNames
import UMP.HITwoGrowAxis

/-! Raw scalar data for a pivot. Membership in the contracted set
is read from the new disjoint-set structure, all numeric entries
are read from the old grid. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {d : Step2 V}
  {s t : UMP.HI.State V F} {e : V → ℕ} {c : Config V}
  {x y z b : V} {A : V → V → F} {G : Grid F}

abbrev Pin := (ℕ × ℕ) × (ℕ × ℕ) × Bool
abbrev MapKey := ℕ × Union.Links
def pin (e : V → ℕ) (d : Step2 V) : Pin :=
  ((e d.c,e d.g),(e d.bud,e d.tip),d.tipRow)

def tagged (a : MapKey) (p : Pin) (i : ℕ) := decide (Union.find a.2 a.1 i = p.2.1.1)

def gridOK (e : V → ℕ) (A : V → V → F) (G : Grid F) : Prop :=
  ∀ i j, G (e i) (e j) = A i j

def pinRow (p : Pin) := if p.2.2 then p.1.1 else p.1.2
def pinCol (p : Pin) := if p.2.2 then p.1.2 else p.1.1
def newRow (p : Pin) := if p.2.2 then p.2.1.2 else p.2.1.1
def newCol (p : Pin) := if p.2.2 then p.2.1.1 else p.2.1.2

def rule (p : Pin) (G : Grid F) (i j : ℕ) (m n : Bool) :=
  let u := pinRow p
  let v := pinCol p
  let a := if m = !p.2.2 then G i v else 0
  let b := if n = p.2.2 then G u j else 0
  let r := (G u v)⁻¹
  if i = newRow p then
    if j = newCol p then r else r*b
  else
    if j = newCol p then -(a*r) else G i j - a*r*b

def replacement (a : MapKey) (p : Pin) (G : Grid F) (i j : ℕ) :=
  rule p G i j (tagged a p i) (tagged a p j)

omit [Field F] [DecidableEq V] in
theorem pin_eq (e : V → ℕ) (d : Step2 V) :
    pinRow (pin e d) = e d.copy.row ∧ pinCol (pin e d) = e d.copy.col ∧
    newRow (pin e d) = e d.pivot.row ∧ newCol (pin e d) = e d.pivot.col := by
  cases h : d.tipRow <;> simp [pinRow,pinCol,newRow,newCol,pin,Step2.copy,Step2.pivot,h]

theorem rule_eq (g : Function.Injective e) (h : gridOK e A G) (d : Step2 V) (x y : V) :
    rule (pin e d) G (e x) (e y) (d.inside x) (d.inside y) = d.after A x y := by
  obtain ⟨r,c,u,v⟩ := pin_eq e d
  unfold gridOK at h
  unfold rule
  simp only [r,c,u,v,g.eq_iff,h,Step2.after,UMP.Frozen.Insertion.update]
  by_cases rx : x = d.pivot.row <;> by_cases cy : y = d.pivot.col <;>
    simp only [rx,cy,ite_true,ite_false] <;> rfl

theorem replacement_eq {a : MapKey} (g : Function.Injective e) (h : gridOK e A G)
    (tag : ∀ z, tagged a (pin e d) (e z) = d.inside z) (x y : V) :
    replacement a (pin e d) G (e x) (e y) = d.after A x y := by
  rw [replacement,tag,tag,rule_eq g h]

end NR53.Ordinary.HI
