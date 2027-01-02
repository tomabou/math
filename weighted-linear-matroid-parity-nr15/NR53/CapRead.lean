import NR53.CappedTrials

/-! A capped readout. At time L+2 a trial with initial bid zero distinguishes fees at most L, even when the full optimum or a price in the input is much larger. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

variable {v : Fin n → F} {r u : ℤ}
variable {L M k : ℕ}

def CutResult (P : ℤ → Prop) (L : ℕ) (y : Bool × ℤ) :=
  (y.1 = true ↔ ∃ v, P v ∧ v ≤ L) ∧ (y.1 = true → BestPrice P y.2 ∧ y.2 ≤ L)

theorem read_zero_bid [Fintype H] (q : OnRoot R x.1) (d : Guarded x.1 n)
    (m : Sound R x.1 P) (b : k < x.2.1)
    (bid : quote x.1 (trialRow n x k) 0) (dur : L+2 ≤ x.1.2.2.1) :
    CutResult (fees R P (trialRow n x k)) L (readAll x L k) := by
  have v := read_capped (M:=0) (L:=L) q d m b (by simpa only [Nat.cast_zero,neg_zero] using bid.1)
    (by simpa only [zero_add] using dur)
  refine ⟨v.1,fun h => ?_⟩
  obtain ⟨⟨a,t⟩,l⟩ := v.2 h
  refine ⟨⟨a,fun w g => ?_⟩,t⟩
  by_cases u : w ≤ L
  · exact l _ ⟨g,u⟩
  · exact t.trans (le_of_not_ge u)

omit [DecidableEq F] in
theorem axis_quote (h : evalAt n y.1.2 i = y.2.1) : quote y (axis F i) 0 := by
  have a (j : Fin n) (b : axis F i j ≠ 0) : j = i := by
    by_contra v; exact b (Pi.single_eq_of_ne v _)
  exact ⟨fun j b => by rw [a j b,h,sub_self],i,by simp [axis],by rw [h,sub_self]⟩

end NR53.Front
