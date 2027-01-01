import FastLDMI.Audit.History.Profile
import FastLDMI.Audit.Signed.Trip
import FastLDMI.Repair.Root
import FastLDMI.Rise.Crown

/-! # Three ways physical prices change

A pivot preserves the signed profile exactly. An upward fee
repair moves it by at most the sum of the increases, and a trip
moves it by at most its duration. These bounds also apply on any
embedded component, without referring to unused array cells.
-/

open Finset LDMI Sum Matrix
namespace FastLDMI.Audit.History
open Polar Arbor Signed

variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
    {q r : V → ℤ} {L M : Matrix V V K} {x y : Store V K}
    {F G : Arbor.Input V K} {s : Finset V} {c θ j : ℤ}

theorem pivot (a : PivotAt F G x.q s) (u : Forest F All x L)
    (b : Assembled F G s x.toBed y L M) : jump x.q y.q = 0 :=
  preserves (a.filtered u.toSurface b).inv

theorem trip {P : Tier.Book V K} {Y : Tier.Bin V K} {R : V → Prop}
    {H J : Change V K}
    (p : Gliding.Transit.Trip P Y R s c θ x H j y J L) :
    jump x.q y.q ≤ j.toNat := by
  obtain ⟨_,σ,h⟩ := Signed.displacement p
  apply Tracks.bound
  refine ⟨Equiv.sumCongr σ σ,?_⟩
  rintro (i|i)
  · change y.q (σ i) ≤ x.q i + _
    have := abs_le.mp (h i)
    omega
  change -y.q (σ i) ≤ -x.q i + _
  have := abs_le.mp (h i)
  omega

variable [Fintype W] [DecidableEq W] {e : W → V} {C : V → Prop}

theorem filters (g : Rise.Bounds e q r L M 0 j)
    (u : IsUnit (L.submatrix e e).det) (v : IsUnit (M.submatrix e e).det) :
    jump (q ∘ e) (r ∘ e) ≤ j.toNat := by
  obtain ⟨f,h⟩ := full_term (Rise.bridge_unit u v).ne_zero
  obtain ⟨b,t⟩ := full_term (Rise.bridge_unit v u).ne_zero
  apply Tracks.bound
  refine ⟨Equiv.sumCongr f b.symm,?_⟩
  rintro (i|i)
  · have w : r (e (f i)) ≤ q (e i) + j := g.up (h i)
    change r (e (f i)) ≤ q (e i) + _
    omega
  have w : q (e (b (b.symm i))) ≤ r (e (b.symm i)) := g.above (t (b.symm i))
  rw [b.apply_symm_apply] at w
  change -r (e (b.symm i)) ≤ -q (e i) + _
  omega

theorem repaired (p : Rise.Repaired e C F G x y L M) (v : Span C e) :
    jump (x.q ∘ e) (y.q ∘ e) ≤ (Rise.increase F G e).toNat :=
  filters p.above (p.old.unit v) (p.new.unit v)

end FastLDMI.Audit.History
