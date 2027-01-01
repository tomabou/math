import FastLDMI.PressAudit.Sweep
import FastLDMI.Global.Delivery.Leaf

/-! All directory cells initialized, with the whole running time of Delivery.evaluate. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
variable [DecidableEq W] [Zero K]
    {p : Pass U W K} {s : Delivery.Stage U K}

def evaluate (w : Axis W) (p : Pass U W K) (X : Matrix U W K) : Frame U W K :=
  let r := sweep p X (fun _ => none) w.indices
  ⟨r.matrix,r.directory,4+r.time⟩

theorem evaluated (w : Axis W) (h : Local p s.core) (X : Matrix U W K) :
    let z := evaluate w p X
    let t := Delivery.evaluate w s X
    z.time = t.time ∧ ∀ j, Holds z.matrix z.directory j (t.val j) := by
  obtain ⟨q,b,_⟩ := swept h X (fun _ => none) w.indices w.nodup
  exact ⟨congrArg (4+·) q,fun j => b j (w.contains j)⟩

def Complete (z : Frame U W K) := ∀ j, (z.directory j).isSome

theorem complete (w : Axis W) (h : Local p s.core) (X : Matrix U W K) :
    Complete (evaluate w p X) := by
  intro j
  obtain ⟨q,e,_⟩ := ((evaluated w h X).2 j).2
  rw [e]
  rfl

/-- A logical column and source descriptor. The column number is the
directory address. The proof only removes the initialization marker. -/
def lookup (z : Frame U W K) (h : Complete z) (j : W) : Sheet U K :=
  (z.matrixᵀ j,(z.directory j).get (h j))

theorem lookup_ok (w : Axis W) (h : Local p s.core) (X : Matrix U W K) :
    (fun j => sheet (lookup (evaluate w p X) (complete w h X) j)) =
      (Delivery.evaluate w s X).val := by
  funext j
  obtain ⟨e,b,q,r⟩ := (evaluated w h X).2 j
  refine Prod.ext e ?_
  let z := evaluate w p X
  have g : (z.directory j).get (complete w h X j) = b := by
    apply Option.some.inj
    rw [Option.some_get]
    exact q
  exact (congrArg unshift g).trans r

end
end FastLDMI.PressAudit
