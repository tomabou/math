import FastLDMI.Execution.Headers.Copy
import FastLDMI.TS2.Chip.Freeze

/-! # Freeze the two arrays by keeping both final cursors. -/

namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress Pulse Pulse.Consecutive

variable {V K : Type} {n m : ℕ}

def sizedFreeze (e : Fin m → V) (L : List V) (P : Front.Picks V K (m+2))
    (t : Fin n → Fin P.length → K) :=
  resume P fun a =>
    follow (observe (retained a.view)) fun r =>
      resume L fun b =>
        observe (do
          let t' := fun i (j : Fin a.size) => t i (j.cast a.agrees)
          let _ ← ref m
          let _ ← ref b.size
          let _ ← ref a.size
          let _ ← ref e
          let _ ← ref b.view
          let _ ← ref r
          let _ ← ref t'
          ref (Layout.mk m b.size a.size e b.view r t'))

theorem sizedFreeze_eq (e : Fin m → V) (L : List V) (P : Front.Picks V K (m+2))
    (t : Fin n → Fin P.length → K) :
    sizedFreeze e L P t = observe (freeze e L P t) := by
  simp only [sizedFreeze,freeze,resume_eq,follow,observe,bind_val,bind_time,Fin.cast_refl,id_eq]

end Chip
end
end FastLDMI.TS2

