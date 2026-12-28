import GMP.Near.Catalog.Interface

/-!
# Linear movement of the arrays between the three directories
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins GMP.Near.Aggregate

variable {k : ℕ} {E D T H Q : Type}

private theorem checkedFirst (p : Method k) (l : Local E D T H Q)
    {x : Raw k E → Run (Initial p E)} (hx : Checked Bit x) :
    Checked Bit (fun v : Allocation k E D =>
      Cost.bind (x v.2) fun z =>
        keep z.1 (keep z.2.1 (keep z.2.2 (l.setup (v.1,z.2.1,home z.2.2))))) := by
  have pre : Move Bit (fun v : D × Initial p E =>
      ((v.2.1,v.2.2.2.1.1.2,v.2.2.2.1.2,v.2.2.2.2),v.1,v.2.2.1,v.2.2.2.1.1.1)) := by
    certify_cost
  have post : Move Bit (fun z : (Plan p × Mask × E × Prefix.Table) ×
      (D × Graph × Depot) × T =>
      (z.1.1,z.2.1.2.1,(((z.2.1.2.2,z.1.2.1),z.1.2.2.1),z.1.2.2.2),z.2.2)) := by
    certify_cost
  have h := Checked.pipe (Checked.frame hx)
    (.output (.input pre (.frame l.inspect)) post)
  exact h

theorem checkedPrepare (p : Method k) (l : Local E D T H Q) :
    Checked Bit (prepare p l) := checkedFirst p l (Aggregate.checkedPrepare p)

theorem checkedStart (l : Local E D T H Q) (r : Short.Picker E) (g : Gate E) :
    Checked Bit (start l r g) := by
  have first : Move Bit (fun v : (ℕ × ℕ) × Cold E T =>
      ((v.1.2,v.2.1,v.2.2.1.1.1.2,v.2.2.1.2,v.2.2.2),(v.2.2.1.1.1.1,v.1.1),v.2.2.1.1.2)) := by
    certify_cost
  have second : Move Bit (fun v : (ℕ × Graph × Mask × Prefix.Table × T) × Short.Call E × Cuts =>
      ((v.1.2.1,v.2.1.1.1,v.1.2.2.1,v.1.2.2.2.1),((v.2.1.2,v.2.2),v.1.1),v.1.2.2.2.2)) := by
    certify_cost
  have third : Move Bit (fun v : (Graph × Depot × Mask × Prefix.Table) × Specification E × H =>
      (v.2.2,(v.1.1,v.2.1.2),v.2.1.1.2,((v.1.2.1,v.1.2.2.1),v.2.1.1.1),v.1.2.2.2)) := by
    certify_cost
  exact .pipe (.input first (.frame (Short.checkedLines r)))
    (.pipe (.input second (.frame l.active))
      (.output (.input third (.frame (Bins.checkedActivate g))) .swap))

theorem checkedActivate (p : Method k) (l : Local E D T H Q)
    (r : Short.Picker E) (g : Gate E) : Checked Bit (activate p l r g) := by
  have m : Move Bit (fun v : (ℕ × ℕ) × Resident p E T => (v.2.1,v.1,v.2.2)) := by
    certify_cost
  have h := Checked.input m (.frame (checkedStart l r g))
  exact h

theorem checkedStop (l : Local E D T H Q) : Checked Bit (stop l) := by
  have pre : Move Bit (fun v : H × Graph × Memory E => ((v.2.1,v.2.2),v.1)) := by
    certify_cost
  have post : Move Bit (fun v : (Graph × Memory E) × T => (v.1.1,v.1.2,v.2)) := by
    certify_cost
  exact .pipe (.input .swap (.frame Bins.checkedRelease)) (.output (.input pre (.frame l.close)) post)

theorem checkedRelease (p : Method k) (l : Local E D T H Q) :
    Checked Bit (release p l) := .frame (checkedStop l)

theorem checkedAsk (p : Method k) (l : Local E D T H Q) (a : Access E) :
    Checked Bit (fun v => keep v.1 (ask p l a v)) := by
  have pre : Move Bit (fun v : Ticket k Q × Working p E H =>
      (((v.2.1,v.1.1),v.1.2),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : Request p Q × Joint E H × ℕ =>
      ((v.1.1.2,v.1.2),(v.1.1.1,v.2.1),v.2.2)) := by certify_cost
  exact .output (.input pre (checkedResolve p a l.small)) post

end GMP.Near.Catalog
