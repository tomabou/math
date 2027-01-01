import FastLDMI.TS2.Gauge.Detect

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

open Motion Scan Port
variable {m : V → V} {D : Decision V K} {s : Scan.State (H V) K}
    {r₀ : ℤ}

open Gliding Gliding.Transit Gliding.Patch
variable {s₀ d θ u : ℤ} {r : V → Prop} {X Y : Polar.Change V K}

theorem column_floor (w : Floor q f l) (v : Motion.Grading q s₀ D)
    (p : (f ᵥ* D.back) i ≠ 0) :
    l ≤ q i ∧ (q i = l → keep q l f ⬝ᵥ D.column i ≠ 0) := by
  have z : (f ᵥ* D.back) i = f ⬝ᵥ D.column i :=
    sum_congr rfl fun k _ => congrArg (_ * ·) (Decision.entry D k i)
  constructor
  · have h : (∑ k, f k * D.back k i) ≠ 0 := p
    obtain ⟨k,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    rw [←v.entry b]
    exact w k a
  intro g
  rw [z] at p
  convert p using 1
  unfold dotProduct
  apply sum_congr rfl
  intro k _
  by_cases e : D.back k i = 0
  · rw [D.entry] at e
    rw [e,mul_zero,mul_zero]
  unfold keep
  rw [if_pos ((v.entry e).trans g)]

def Bound (P : Input V K) (h b : V) (f : V → K) (d : ℤ) :=
  ∀ S, Offer P h b f S → d ≤ cost P.pay S

def rate (q : V → ℤ) (h : V) (l d : ℤ) := min l (d + q h)

theorem balance (a : Packet P h b₀ f) (F : Arbor.Forest P All y L)
    (k : Motion.Plan y.m y.B {h} y.q s₀ D) (v : Sees y.m (tight y.q y.B) h D)
    (j : Bound P h b₀ f d) (p : Floor y.q (pull L f) (rate y.q h l d)) :
    Floor (D.next y.m y.q 1) (pull L f ᵥ* D.back) (min l (d + (y.q h - 1))) := by
  intro i n
  obtain ⟨z,t⟩ := column_floor p k.graded n
  rw [Decision.next,one_mul]
  by_cases e : D.down y.m i
  · rw [(D.step_neg _ _).mpr e]
    by_cases g : y.q i = rate y.q h l d
    · obtain ⟨S,o,b⟩ := a.down F v p e (t g)
      have h := j S o
      unfold rate at *
      omega
    unfold rate at *
    omega
  have b := (D.options y.m i).resolve_left ((D.step_neg _ _).not.mpr e)
  unfold rate at *
  omega

theorem transfer (p : Floor q f l) (k : Polar.Respects q o M) : Floor o (f ᵥ* M) l := by
  intro i n
  have h : (∑ j, f j * M j i) ≠ 0 := n
  obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x,w⟩ := mul_ne_zero_iff.mp h
  exact (p j x).trans (k w)

end Gauge

end
end FastLDMI.TS2
