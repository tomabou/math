import FastLDMI.Audit.Signed.Trip
import FastLDMI.TS2.Activation.Trip

/-! # Price ranges for a dual walk, including the initial cold marks -/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Arbor TS2 Gliding Gliding.Transit

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {x y : Store V K} {h : V}
    {L : Matrix V V K} {u b : ℤ}

omit [Fintype V] [Field K] in
theorem ice (m : V → V) (t : Finset V) (r : 0 ≤ u) (a : Box x.q b) :
    Box (Dock.ice m t x u).q (b+u) := by
  intro i
  change |Ferry.height u (Dock.idle m t) x.q i| ≤ _
  have z := abs_le.mp (a i)
  unfold Ferry.height
  split <;> exact abs_le.mpr (by constructor <;> omega)

theorem track (r : 0 ≤ u) (a : Box x.q b)
    {M H : Polar.Change V K} {j : ℤ} {A : Matrix V V K}
    (p : Trip (Tier.plain P) .empty (Dock.all V) {h} 0 u
      (Dock.ice P.mate {h} x u) M j y H A) (s : j ≤ u) :
    Box y.q (b+u+u) := by
  intro i
  exact (drift p (ice P.mate {h} r a) i).trans (add_le_add_right s _)

theorem journey (r : 0 ≤ u) (a : Box x.q b)
    (p : Activation.Journey P h u x L y) :
    Box y.q (b+u+u) := by
  obtain ⟨_,_,_,_,_,t⟩ := p
  exact track r a t le_rfl

end FastLDMI.Audit.Signed
