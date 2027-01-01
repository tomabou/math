import FastLDMI.Audit.Field.Boundary
import FastLDMI.Execution.Ordinal

/-!
Transfer the ordinal convention to the actual Matoya instructions.
An incoming index is a stored offset. Equality compares two scalar
offsets. Reading a bit table or an array uses that same offset.
-/
namespace FastLDMI.Audit.FieldCheck.Address
open LDMI

variable {K W I A : Type} {d : Axis I} {o : Ops K W}

theorem number (a : Axis I) (i : I) : a.address i = Cursor.number a i := by
  have e := Cursor.position a (a.address_lt i)
  simpa only [List.get_eq_getElem,Axis.at_address] using e.symm

theorem enumerate (k : LoopBound d) :
    k.indices.map d.address = List.range' 0 k.indices.length := by
  rw [k.full,show d.address = Cursor.number d from funext (number d)]
  rw [Cursor.counter,Cursor.width_len]
  rfl

theorem steps (k : LoopBound d) :
    k.evaluate.value = Cursor.width d ∧ k.evaluate.trace.length = 9 := by
  rw [Cursor.width_len]
  exact ⟨k.size.exactSize,k.time⟩

theorem compare [DecidableEq I] (a : Axis I) (i j : I) :
    (Atom.eqIdx (o := o) a).fire (i,j) =
      .single (decide (a.address i = a.address j)) .eqIdx := by
  have h : Function.Injective a.address := by
    rw [show a.address = Cursor.number a from funext (number a)]
    exact Cursor.inj _
  simp only [Atom.fire,h.eq_iff]

/-- Offsets outside the occupied segment are unconstrained. -/
def represents (d : Axis I) (w : I → A) (m : ℕ → Option A) :=
  ∀ i, m (d.address i) = some (w i)

theorem read {w : I → A} {m : ℕ → Option A} (e : represents d w m) (i : I) :
    let a := (Atom.read (o := o) d).fire (w,i)
    m (d.address i) = some a.value ∧ a.trace = [.read] :=
  ⟨e i,rfl⟩

theorem member [DecidableEq I] {w : I → Bool} {m : ℕ → Option Bool}
    {s : Finset I} (e : represents d w m) (r : d.encode s = w) (i : I) :
    let a := (Atom.member (o := o) d).fire (s,i)
    m (d.address i) = some a.value ∧ a.trace = [.read] := by
  subst w
  exact ⟨e i,rfl⟩

theorem view [DecidableEq I] {w : I → Bool} {m : ℕ → Option Bool}
    (e : represents d w m) {r : Execution (Finset I)} (u : (Atom.view (o := o) d).Fires w r) :
    represents d (d.encode r.value) m ∧ r.trace = [.alias] := by
  change r.aliases d.encode w at u
  rw [u.1]
  exact ⟨e,u.2.1⟩

end FastLDMI.Audit.FieldCheck.Address
