import FastLDMI.Global.Manual.Roll

/-! # A quadratic total budget for the complete schedule -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def rate (N R : ℕ) := 500*(1+N+R)
def time (N R : ℕ) (C : Finset V) := rate N R*(2*C.card - 1)

def work (N R : ℕ) (C : Finset V) (m : V → V) :=
  3+ ∑ i ∈ sons C m, (18+43*N+time N R (part C m i))

theorem split_work (N R : ℕ) (C : Finset V) (m : V → V) :
    work N R C m = 3+(sons C m).card*(18+43*N)+rate N R*
      (∑ i ∈ sons C m, (2*(part C m i).card - 1)) := by
  simp only [work,time,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul];ring

theorem work_le (N R : ℕ)
    (p : (∑ i ∈ sons C m, (part C m i).card) = C.card) :
    work N R C m + 400*(1+N+R) ≤
      rate N R*(2*C.card+1) := by
  have z := total (by decide : 0 < 2) p
  rw [split_work,← z]
  have := Nat.zero_le (sons C m).card
  unfold rate
  nlinarith

theorem branch_le (N R : ℕ) (z : Split C m) :
    work N R C m + 360*(1+N+R) ≤ time N R C := by
  have j := total (by decide : 0 < 2) z.parts
  have k := z.many
  have t : 2*C.card-1 =
      (∑ i ∈ sons C m, (2*(part C m i).card-1))+((sons C m).card-1) := by omega
  rw [time,t,split_work,mul_add,rate]
  generalize (sons C m).card = a at *
  generalize (∑ i ∈ sons C m, (2*(part C m i).card-1)) = b at *
  obtain ⟨t₀,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a from k)
  rw [show 2+t₀-1=t₀+1 by omega]
  nlinarith only [Nat.zero_le N,Nat.zero_le R,Nat.zero_le t₀,
    Nat.zero_le (N*t₀),Nat.zero_le (R*t₀)]

theorem scan_ok {k : Children V W K} (types : Types s C m)
    (paid : ∀ i ∈ sons C m, (k i (part C m i)).time ≤ 4+time v.len R (part C m i))
    (len : ∀ i ∈ sons C m, (k i (part C m i)).val.length ≤ 2*(part C m i).card-1) :
    (scan v C m k s).time ≤ work v.len R C m := by
  have b : ∀ i ∈ s, i ∈ sons C m := fun _ t => types.2 ▸ List.mem_toFinset.mpr t
  apply le_trans (scan_time (f:=fun i => 4+time v.len R (part C m i)) types.1
    (fun i t => paid _ (b _ t)) ?_)
  · rw [work,types.2]
    apply Nat.add_le_add_left
    exact sum_le_sum fun _ _ => by dsimp;omega
  intro i p
  have := len _ (b i p)
  have t : (part C m i).card ≤ v.len := by rw [Axis.length_eq];exact card_le_univ _
  omega

end
end FastLDMI.Global.Manual
