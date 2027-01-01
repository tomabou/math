import FastLDMI.TS2.Transfer.Kernel
import FastLDMI.Global.Finder.Push

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}
open Star (unitVec unit_dot dot_unit)
variable {T : Matrix U V K} {J : Finset U}

theorem at_center (s : Shelf heads K) (B : Matrix V V K) (e : s.slots.hub h = h) :
    gram s.rows B h = s.rows *ᵥ B h := by
  have y : (heads (g h)).val = h := e
  ext i
  change s.rows h ⬝ᵥ B *ᵥ s.rows i = s.rows i ⬝ᵥ B h
  rw [← y,s.row,(s.valid _).unit,dot_lone,unit_dot]
  exact dotProduct_comm _ _

theorem accepts_pair (s : Shelf heads K) (e : Link B h b r)
    (w : Port.Isolated id {h,b} (Port.hub heads)) (p : ∀ i, s.Label i) :
    accepts heads (slide (B + Gauge.spoke b r) * turn K {h,b}) (s.flags.virtual p) ↔
    s.slots.Success (gram s.rows B) (gram s.rows B h) (s.selected p) (s.rows *ᵥ r) := by
  have g := (s.ready p).apart_terminals w
  have q := ((s.ready p).conormal.addTerminals g Function.injective_id).close
    (B + Gauge.spoke b r)
  rw [Finset.image_id,e.kernel g,s.push] at q
  rw [accepts,Matrix.mul_assoc,at_center (h := h) s B (w.fix h (by simp))]
  exact q


end
end FastLDMI.TS2.Transfer
