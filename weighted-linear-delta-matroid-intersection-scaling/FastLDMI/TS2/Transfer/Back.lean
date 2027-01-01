import FastLDMI.TS2.Transfer.Ports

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
open Gauge Activation
variable (a : Packet P h b f) (u : Arbor.Forest P All y L)
    (d : Genuine.Open P All y.toBed L X) (z : Floor y.q (Gauge.pull L f) l)

theorem amount_iff (v : Packet P h b f) (y : Store V K) (L : Matrix V V K) (l : ℤ) :
    settled (admit P b f) (latest y L b f l).q {h,b} D ↔
      Offer P h b f D ∧ cost P.pay D = l - y.q h := by
  rw [← v.amount y.q l]
  exact and_assoc.symm

include a u d z

theorem forward (v : Offer P h b f D) (k : cost P.pay D = l - y.q h) :
    ∃ E, (slots y.toBed X).Success (X.contact y.toBed id) (X.contact y.toBed id h)
      E (X.grade *ᵥ Gauge.keep y.q l (Gauge.pull L f)) := by
  obtain ⟨p,m⟩ := virtual_at (a.ready u z).toSurface a.checked a.singles
    (on_cover a u d z) ((amount_iff a y L l).mpr ⟨v,k⟩)
  exact ⟨_,(check a u d p l).mp m⟩

theorem backward (v : (slots y.toBed X).Success (X.contact y.toBed id)
    (X.contact y.toBed id h) D (X.grade *ᵥ Gauge.keep y.q l (Gauge.pull L f))) :
    Port.Distinct y.m D ∧ Offer P h b f (D.biUnion X.output) ∧
      cost P.pay (D.biUnion X.output) = l - y.q h := by
  have g := (Compress.pairProbe.mp v).1
  refine ⟨g,?_⟩
  have w : (board u.toSurface d).slots.Allowed D := by
    rw [board_slots]
    exact ⟨subset_univ _,g⟩
  rw [← board_mask _ _ w,← amount_iff a y L l]
  apply exact_at (a.ready u z).toSurface a.checked a.singles (on_cover a u d z)
  apply (check a u d _ l).mpr
  rwa [Shelf.read_ok w]


end
end FastLDMI.TS2.Transfer
