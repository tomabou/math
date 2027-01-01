import FastLDMI.TS2.Gauge.Packet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Port

def keep (q : V → ℤ) (l : ℤ) (f : V → K) := fun i => if q i = l then f i else 0

def Mark (m : V → V) (B : Matrix V V K) (h b : V) (f : V → K) :=
  ∃ r, Distinct m r ∧ Reg (B + spoke b f) (spread m r ∪ {h,b})

namespace Packet
variable (a : Packet P h b₀ f) (d : Arbor.Forest P All y L)
include a

theorem amount (q : V → ℤ) (l : ℤ) : -cost (prices q b₀ l) {h,b₀} = l - q h := by
  rw [cost,sum_pair a.apart]
  simp [prices,a.apart]
  ring

include d

theorem resonance (l : ℤ) :
    tight (prices y.q b₀ l) (y.B + spoke b₀ (pull L f)) =
      tight y.q y.B + spoke b₀ (keep y.q l (pull L f)) := by
  have z := a.zero_at d _ a.two
  have z' : keep y.q l (pull L f) b₀ = 0 := by simp [keep,z]
  ext i j
  simp only [tight,lead,of_apply,add_apply,Pi.neg_apply]
  by_cases c : i = b₀
  · subst i
    rw [a.none d,zero_add,ite_self,zero_add,atHead _ _ _ z,atHead _ _ _ z']
    by_cases b : j = b₀
    · subst j;simp [z,z']
    simp [prices,b,keep,eq_comm]
  by_cases b : j = b₀
  · subst j
    rw [a.right d,zero_add,ite_self,zero_add,atTail _ _ _ z,atTail _ _ _ z']
    simp [prices,c,keep]
    split <;> simp
  rw [Gauge.apart _ c b,Gauge.apart _ c b]
  simp [prices,c,b]

theorem value (p : Floor y.q (pull L f) l) {r : Finset V} (w : Offer P h b₀ f r) :
    l - y.q h ≤ cost P.pay r := by
  rw [← a.amount]
  exact (a.ready d p).toSurface.value a.singles a.checked w.1 w.2

theorem mark (p : Floor y.q (pull L f) l) :
    (∃ r, Offer P h b₀ f r ∧ cost P.pay r = l - y.q h) ↔
      Mark y.m (tight y.q y.B) h b₀ (keep y.q l (pull L f)) := by
  have e := (a.ready d p).toSurface.equality a.singles a.checked
  change Arbor.Equality _ (prices y.q b₀ l) _ ↔
    ∃ r, Distinct y.m r ∧ Reg (tight (prices y.q b₀ l) (y.B + spoke b₀ (pull L f)))
      (spread y.m r ∪ {h,b₀}) at e
  rw [Arbor.Equality,a.amount,a.resonance d] at e
  refine Iff.trans ?_ e
  simp only [Offer,and_assoc]
  rfl

end Packet

end Gauge

end
end FastLDMI.TS2
