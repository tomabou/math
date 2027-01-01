import FastLDMI.Window.Reporter.Small

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
variable {u₀ : Axis (H V)} {a : Indexing V} {hi lo : List (H V)}

variable [DecidableEq K]

theorem Schedule.each (p : Schedule z order a) (q : a₀.Accurate z t κ)
    (v : a₀.sheets = pages a) (w : Frontier z t z₁) (i : H V) :
    Cost.weightOf a₀ z₁ i ≤ match i with
    | inl h => if h ∈ Motor.opened z then (small z a h).card + 1 else 0
    | inr _ => 0 := by
  unfold Cost.weightOf
  split
  · rename_i m
    have b := m.2
    have h : a₀.past.hub i = i := q.past.hub ▸ Total.fixed_source q w i m.1 b
    rw [Clerk.burst,h,v] at b
    rw [h,v]
    cases i with
    | inr i => contradiction
    | inl i =>
      have y : i ∈ Motor.opened z := by
        by_contra e
        simp [pages,p.asleep e] at b
      rw [p.side];simp [y]
  exact Nat.zero_le _

theorem Schedule.spent (p : Schedule z order a) (q : a₀.Accurate z t κ)
    (v : a₀.sheets = pages a) (w : Frontier z t z₁) :
    Cost.spent a₀ z₁ ≤ Reporter.burden z a + (Motor.opened z).card := by
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => p.each q v w i))
  rw [Fintype.sum_sum_type]
  simp [← sum_filter,sum_add_distrib,Reporter.burden]

theorem Schedule.reopens (p : Schedule z order a) (q : a₀.Accurate z t κ)
    (v : a₀.sheets = pages a) (w : Frontier z t z₁)
    (r : Gain.Splits E z.m (scatter z) (Motor.opened z)) :
    Bound.reopens (display z t) (display (release z) t) a₀ z₁ (keep z.m a) ≤
      1 + 2 * Gain.lightBill E z.m (scatter z) + 3 * Gain.bill E z.m (scatter z) := by
  have i := p.spent q v w
  have h := p.light w.arrival
  have y := p.burden r
  have e := Gain.expansion r t
  have l := r.cost
  unfold Bound.reopens
  omega

end Reporter

end
end FastLDMI.Gliding
