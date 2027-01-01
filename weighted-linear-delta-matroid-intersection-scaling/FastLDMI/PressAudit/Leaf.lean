import FastLDMI.PressAudit.Fill
import FastLDMI.PressAudit.Shots

/-! Exact operational replacement of Global.Delivery.leaf for the compiled core. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq U] [DecidableEq W] [Field K]
    {p : Pass U W K} {s : Delivery.Stage U K}

/-- The proof of initialization in `lookup` has no runtime data.
The directory aliases the same matrix in both later passes. -/
def leaf (w : Axis W) (h : Local p s.core) (X : Matrix U W K) :=
  let z := evaluate w p X
  let t := lookup z (complete w h X)
  let Y := fill w (fun j => (t j).2) s z.matrix
  let P := shots w s t
  let b := Pulse.join Y.value P.value
  MM.Result.mk b.val (z.time+1+(Y.cost+1+(P.cost+1+b.time)))

/-- A solution for a whole stage, uniformly over all right-hand sides. -/
def Runs (W : Type) [DecidableEq W] (s : Delivery.Stage U K) :=
  ∃ p : Pass U W K, ∃ h : Local p s.core, ∀ (w : Axis W) (X : Matrix U W K),
    let b := Delivery.leaf w s X
    leaf w h X = ⟨b.val,b.time⟩

variable [Fintype U] [Fintype W] [DecidableEq K]

theorem leaf_ok (w : Axis W) (h : Local p s.core) (e : Supported s)
    (X : Matrix U W K) :
    let b := Delivery.leaf w s X
    leaf w h X = ⟨b.val,b.time⟩ := by
  let z := evaluate w p X
  let t := lookup z (complete w h X)
  obtain ⟨v,b⟩ := (denotes_iff ..).mp (fill_ok w (fun j => (t j).2) h e X)
  change (fill w (fun j => (t j).2) s z.matrix).value =
    (Delivery.fill w s (Delivery.evaluate w s X).val X).val at v
  have y := (evaluated w h X).1
  have a := all_shots w h X
  simp only [leaf,Delivery.leaf,Pulse.bind_val,Pulse.bind_time,a,y]
  rw [show (fill w (fun j => (t j).2) s z.matrix).cost =
    (Delivery.fill w s (Delivery.evaluate w s X).val X).time from b,v]
  rfl

theorem runs (h : Local p s.core) (e : Supported s) : Runs W s :=
  ⟨p,h,fun w X => leaf_ok w h e X⟩

end
end FastLDMI.PressAudit
