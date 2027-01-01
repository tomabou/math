import FastLDMI.Audit.FiniteCargo.Fits
import FastLDMI.Global.Strip.Make
import FastLDMI.Global.Lineup.Trim

/-! Grouping and trimming select records from the input, including when a malformed trailing group is not emitted. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K]

theorem Fits.tail {b : Manual.Entry V W K} {S : Manual.Script V W K}
    (h : Fits L (b::S)) : Fits L S :=
  h.of_subset fun _ e => List.mem_cons_of_mem _ e

theorem Fits.split {S : Manual.Script V W K} (h : Fits L S) :
    Fits L (Strip.split S).1 ∧ ∀ B ∈ (Strip.split S).2, Fits L B := by
  induction S with
  | nil => exact ⟨fits_nil,fun _ e => False.elim (List.not_mem_nil e)⟩
  | cons b S ih =>
    obtain ⟨a,c⟩ := ih h.tail
    obtain ⟨e,f⟩ := h b List.mem_cons_self
    have r := a.cons b e f
    change Fits L (Strip.push b (Strip.split S)).1 ∧
      ∀ B ∈ (Strip.push b (Strip.split S)).2, Fits L B
    simp only [Strip.push]
    split
    · exact ⟨r,c⟩
    refine ⟨fits_nil,?_⟩
    intro B t
    rcases List.mem_cons.mp t with rfl | t
    · exact r
    exact c B t

theorem Fits.groups [Fintype V] [Fintype W] [DecidableEq K] {S : Manual.Script V W K} (h : Fits L S) :
    ∀ B ∈ (Strip.make S).val, Fits L B := by
  rw [Strip.make_val]
  exact h.split.2

theorem Fits.trim {S : Manual.Script V W K} (h : Fits L S) (d : Seek.Mask V) :
    Fits L (Lineup.trim d S).val := by
  simp only [Lineup.trim,roll_val,bind_val,ref_val,Pulse.cons,test_val]
  induction S with
  | nil => exact fits_nil
  | cons b S ih =>
    rw [List.foldr_cons]
    split
    · exact fits_nil
    have z := h b List.mem_cons_self
    exact (ih h.tail).cons b z.1 z.2

end
end FastLDMI.FiniteCargo
