import FastLDMI.Global.Finder.Charge

/-! # Relating the weighted search charge to actual flipped pairs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

theorem count {α : ℕ} {H : Finset (Axes T I)}
    (r : Root s D) (m : Query.Selected (wire s) F.live goal t d b)
    (u : s.Affordable H α) (p : 1 ≤ α) :
    (Shelf.charged s.ranking.toTrack s.slots.hub H d).card ≤
      2*α*(resolved s d).card := by
  obtain ⟨j,z,h⟩ := r.layered.read m.mem m.reg m.max
  have c := ((r.layered.compiles t m.mem).read m.reg).1
  have f := (h.read r.layered.model r.represent).1
  rw [recover z]
  have w := Shelf.charged_total (W := axes (∅ : Finset T) (a.layout.realSupport s.flags j))
    c z u p f
  apply w.trans
  simp [axes]
  <;> nlinarith

end
end FastLDMI.Global.Finder
