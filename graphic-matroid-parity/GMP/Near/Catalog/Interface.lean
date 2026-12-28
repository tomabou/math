import GMP.Near.Short.Tests

/-!
# A common operating interface for both physical thresholds

The user data E live at a single location. Each operation can
either keep them there, or move them out and restore the changed
user state without copying an array. Every other table belongs
to the static preparation or to one numerical epoch.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins GMP.Near.Aggregate

abbrev Specification (E : Type) := (E × Cuts) × ℕ

structure Local (E D T H Q : Type) where
  setup : D × Graph × Depot → Run T
  inspect : Checked Bit (fun v => keep v (setup v))
  install : Specification E × T → Run H
  active : Checked Bit (fun v => keep v.1 (install v))
  discard : H → Run T
  close : Checked Bit discard
  small : Small E Q H

variable {k : ℕ} {E D T H Q : Type}

abbrev Plan (p : Method k) := Source k × p.State
abbrev Cold (E T : Type) := Graph × Memory E × T
abbrev Resident (p : Method k) (E T : Type) := Plan p × Cold E T
abbrev Working (p : Method k) (E H : Type) := Plan p × Joint E H
abbrev Allocation (k : ℕ) (E D : Type) := D × Raw k E
abbrev Ticket (k : ℕ) (Q : Type) := Near.Row k × Ask Q

def prepare (p : Method k) (l : Local E D T H Q) (v : Allocation k E D) :
    Run (Resident p E T) :=
  Cost.bind (Aggregate.prepare p v.2) fun z =>
    keep z.1 (keep z.2.1 (keep z.2.2 (l.setup (v.1,z.2.1,home z.2.2))))

def supply (r : Short.Picker E) (v : (ℕ × ℕ) × Cold E T) :=
  Short.lines r ((home v.2.2.1,v.1.1),v.2.2.1.1.2)

def start (l : Local E D T H Q) (r : Short.Picker E) (g : Gate E)
    (v : (ℕ × ℕ) × Cold E T) : Run (Joint E H) :=
  Cost.bind (supply r v) fun c =>
  Cost.bind (l.install (((v.2.2.1.1.2,c),v.1.2),v.2.2.2)) fun w =>
    let a := activate g ((v.2.1,v.1.2),c,v.2.2.1)
    ((a.1,w),a.2)

def activate (p : Method k) (l : Local E D T H Q) (r : Short.Picker E) (g : Gate E)
    (v : (ℕ × ℕ) × Resident p E T) : Run (Working p E H) :=
  keep v.2.1 (start l r g (v.1,v.2.2))

def stop (l : Local E D T H Q) (v : Joint E H) : Run (Cold E T) :=
  let a := Bins.release v.1
  let t := l.discard v.2
  ((a.1.1,a.1.2,t.1),a.2+t.2+1)

def release (p : Method k) (l : Local E D T H Q)
    (v : Working p E H) : Run (Resident p E T) :=
  keep v.1 (stop l v.2)

def ask (p : Method k) (l : Local E D T H Q) (a : Access E)
    (v : Ticket k Q × Working p E H) : Run (Working p E H × ℕ) :=
  let r := resolve p a l.small (((v.2.1,v.1.1),v.1.2),v.2.2)
  (((v.2.1,r.1.1),r.1.2),r.2)

end GMP.Near.Catalog
