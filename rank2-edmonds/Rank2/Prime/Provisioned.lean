import Rank2.Prime.Charge

/-! Conversion from a fixed number of charged stages to the prime solver complexity contract. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Provision
open Numeric.Flash Polynomial
open Star.Scout (seekW probeW probeH)
variable {d m : ℕ} {P Q R : ℕ[X]} {ε s D : ℝ} {need : Bool}

variable {u v w n : ℕ}

theorem allowed (E : Supply d m) (hm : 5 ≤ m) (hd : 3 ≤ d)
    (hp : BoolMM.Correct E.lib u P) (hq : need = true → ∀ r, WeightCorrect r (E.weight r) v Q)
    (hr : Fast.Avoids E.choose w R) :
    Available E (price d m P Q R u v w) need := by
  refine ⟨hm,hd,⟨u,P,hp,?_,?_,?_⟩,?_,?_⟩
  · change seekW _ _ _ ≤ rate m u v w; unfold rate; omega
  · change probeW _ _ _ ≤ rate m u v w; unfold rate; omega
  · intro h
    change _ ≤ step d m P Q R h; unfold step; omega
  · intro he r
    refine ⟨v,Q,hq he r,?_,?_⟩
    · change v ≤ rate m u v w; unfold rate; omega
    intro h
    change _ ≤ step d m P Q R h; unfold step; omega
  intro _
  refine ⟨w,R,hr,?_,?_⟩
  · change time m w ≤ rate m u v w; unfold rate; omega
  intro h
  change _ ≤ step d m P Q R h; unfold step; omega

def Fixed (need : Bool) (n : ℕ) :=
  ∀ d m : ℕ, ∀ (E : Supply d m) (T : Tariff m), Available E T need →
    ∃ q : Cut.PrimeSolver d m,
      ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
      (hi : Cut.Admissible g h z a C b), Naji.Prime (Cut.system hi.pairwise hi.active).edge →
      Cut.NoCenter (Rect.normal a C b) →
      Executes T g h n q (Cut.normalized z a C b) (Cut.PrimeAnswer need a C b)

theorem speed (hε : 0 < ε) (h : Fixed need n) : Cut.PrimeSpeed need (Star.exponent need ε) := by
  obtain ⟨a,A,P,hA,fa⟩ := Star.library_speed hε
  obtain ⟨b,B,Q,hB,fb⟩ := combine hε need
  obtain ⟨c,C,R,hC,fc⟩ := guards
  obtain ⟨D,hD,hb⟩ := totals need hε hA hB hC n
  obtain ⟨J,hJ⟩ := bits P Q R n
  refine ⟨a+b+c+3,D,J,hD,?_⟩
  intro d m hm hd
  have ht : a+b+c+3 ≤ d :=
    (Nat.le_mul_of_pos_right _ (show 0 < width m ^ 2 by unfold width; positivity)).trans hd
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at hd
  obtain ⟨L,u,hL,hu⟩ := fa d m (by omega)
  obtain ⟨q,v,hq,hv⟩ := fb d m hm (by omega)
  obtain ⟨r,w,hr,hw⟩ := fc d m (by omega)
  let E : Supply d m := ⟨⟨0,by omega⟩,L,q,r⟩
  obtain ⟨p,hp⟩ := h d m E _ (allowed E hm (by omega) hL hq hr)
  refine ⟨p,n*rate m u v w,?_,hb ⟨m,u,v,w,hu,hv,hw⟩⟩
  intro K _ _ g h z a C b hi hg hn
  exact Yields.weaken (hp K g h z a C b hi hg hn) le_rfl (hJ d m h u v w)

end Provision

end Rank2.Prime
