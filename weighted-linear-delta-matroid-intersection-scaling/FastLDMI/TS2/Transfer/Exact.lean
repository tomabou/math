import FastLDMI.TS2.Direct.Real
import FastLDMI.TS2.Border.Optimum
import FastLDMI.Arms.Offers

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

def gate (x : Bed V K) (t : Finset V) := slide (tight x.q x.B) * turn K t

def settled (P : Input V K) (q : V → ℤ) (t D : Finset V) :=
  P.paired id D ∧ Reg P.mat (D ∆ t) ∧ cost P.pay D = -cost q t

theorem gate_iff (a : Surface P All x L) (u : Singles P t) (p : Alt P.mat) (D : Finset V) :
    (∃ z, accepts a.ports (gate x t) z ∧ ∀ j,
      proposal (a.ports j) (cover P x L t j) (· ⊆ univ) (cut (name x.m) j D) (z j)) ↔
    settled P x.q t D := by
  let mask : Arms.Allowed (name x.m) := fun _ d => d ⊆ univ
  have m := real_parts (C := gate x t) (D := D) (A := mask) (a.full u p)
  have e := (a.physical u p).equality (J := D)
  change (assembly P x L t).legal D →
    (Reg P.mat (D ∆ t) ∧ (assembly P x L t).fee D = cost (assembly P x L t).q t ↔
    ∃ Q, (assembly P x L t).Exact D Q ∧
      Shows (slide (tight (flipPrice (flipPrice x.q t) t) x.B) * turn K t * Q) ∅) at e
  rw [flip_twice,Arbor.amount,Arbor.bill] at e
  refine m.trans ?_
  change (∀ i, mask i _) ∧ (assembly P x L t).legal D ∧
    (∃ Q, (assembly P x L t).Exact D Q ∧ Shows (gate x t * Q) ∅) ↔ _
  rw [and_iff_right (show ∀ i, mask i (cut (name x.m) i D) from fun _ => subset_univ _),
    settled,← a.leg t D]
  exact and_congr_right fun k => (e k).symm

theorem guard (a : Surface P All x L) (p : Alt P.mat) (t : Finset V) :
    Context (tests a.ports K) (accepts a.ports (gate x t)) :=
  accepts_context ((slide_iso (tight_alt (a.skew (Span.all V) p) x.q)).mul (turn_iso ..)) _


end
end FastLDMI.TS2.Transfer
