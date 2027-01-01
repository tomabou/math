import FastLDMI.Audit.PriceOrder.Invariant
import FastLDMI.Window.Warm.Drain
import FastLDMI.Window.Point.Write
import FastLDMI.Window.Tourney.Stream
import FastLDMI.Parcel.Sort

/-!
The five use sites of the dual-key sorter. In each equation the
amount attributed to sorting is the length of the log from which the
caller also takes the returned list. Costs of surrounding traversals
and calls retain their original charges.
-/

open Matrix Finset LDMI
namespace FastLDMI.PriceOrder
open Gliding DTree MM
noncomputable section

variable {V K : Type}

theorem signed_keys (q : V → ℤ) (i : Signed V) :
    (Gliding.sign q i).natAbs = (q (Sum.elim id id i)).natAbs := by
  cases i <;> simp [Gliding.sign]

/-- Warm-start keys consist of a single scalar index and one tag.
This is a bound on each key, irrespective of the number of keys. -/
theorem event_key (z : Gliding.Trace V) (k : V → ℕ) (i : Signed V) :
    let t := Sum.elim z.stamp k i
    let bit := Sum.elim (fun _ => 0) (fun _ => 1) i
    Gliding.event z k i = ((t + t + bit : ℕ) : ℤ) ∧
      (Gliding.event z k i).natAbs ≤ 2*t + 1 := by
  cases i <;> simp [Gliding.event] <;> omega

theorem stream (v : Axis V) (p : V → MM.Result Bool) (q : V → ℤ) :
    Gliding.Tourney.stream v p q =
      let k := Gliding.Session.Add.choose p v.indices
      let h := run q k.value
      ⟨h.value,k.cost+h.log.length+20⟩ := by
  rw [Gliding.Tourney.stream,← sort_eq]
  rfl

variable [DecidableEq V]

theorem numbered (v : Axis V) (C : Finset V) (q : V → ℤ) (z : ℕ) :
    Parcel.plan v C q z = (do
      let a ← Pulse.collect v C
      let l ← Pulse.invoke (run q a).result
      Batched.chunks z l) := by
  rw [Parcel.plan,← sort_eq]

theorem classes (v : DTree.Index V) (q : V → ℤ) :
    Gliding.addresses v q =
      let r := v.add v
      let t := r.value.fill (0:ℤ) (fun i => ⟨Gliding.sign q i,7⟩)
      let b := r.value.fill (none : Option (Signed V)) (fun _ => ⟨none,1⟩)
      let d := run t.value r.value.list
      let h := Gliding.label t.value b.value d.value
      ⟨h.value,r.cost+t.cost+b.cost+d.log.length+h.cost+21⟩ := by
  rw [Gliding.addresses,← sort_eq]
  rfl

theorem warm (v : DTree.Index V) (z : Gliding.Trace V) (k : V → ℕ) :
    Gliding.makeOrder v z k =
      let u := v.add v
      let a := u.value.fill (0:ℤ) fun i => ⟨Gliding.event z k i,10⟩
      let l := run a.value u.value.list
      ⟨l.value,u.cost+a.cost+l.log.length+18⟩ := by
  rw [Gliding.makeOrder,← sort_eq]
  rfl

variable [Field K]
theorem point (v : Axis V) (π : Foil.Plate V K) (a : V → Star.Kind)
    (z : Gliding.Trace (Polar.H V)) (ρ : V → V → MM.Result K) :
    Gliding.Point.write v π a z ρ =
      let r := Gliding.Spool.fill v fun i => ⟨Gliding.Point.rank z i,10⟩
      let y := run r.value v.indices
      let g := Gliding.Spool.fill v fun _ => ⟨(0:K),2⟩
      let p := Gliding.Point.triangular π a z ρ y.value g.value
      ⟨p.value,r.cost+y.log.length+g.cost+p.cost+40⟩ := by
  rw [Gliding.Point.write,← sort_eq]
  rfl

end
end FastLDMI.PriceOrder
