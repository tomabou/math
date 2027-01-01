import FastLDMI.Global.Lineup.Trim

/-! # An additive charge for the executor -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Lineup
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}

def pay (q : Device V W) (β R : ℕ) (keep : Mask V) (R₀ : Register V W K)
    (S : Script V W K) :=
  let ρ := unitRate q β R
  1000 * (q.ω.len+1) * S.length +
    ρ * (q.base^2 * ((12*q.c.γ+11) * tally (weight univ) S) +
      tally (Strip.spent keep (debit q.c q.base R₀)) S) + tally (stamp q.ω q.c.γ) S

theorem pay_add (q : Device V W) (β R : ℕ) (keep : Mask V) (R₀ : Register V W K)
    (S T : Script V W K) :
    pay q β R keep R₀ (S++T) = pay q β R keep R₀ S + pay q β R keep R₀ T := by
  simp only [pay,tally_append,List.length_append]
  ring

theorem minimum (q : Device V W) (β R : ℕ) (keep : Mask V) (R₀ : Register V W K)
    (b : Entry V W K) (S : Script V W K) :
    300 + (b::S).length*30 + 600*(q.ω.len+1) ≤ pay q β R keep R₀ (b::S) := by
  unfold pay
  simp only [List.length_cons,mul_add,mul_one,add_mul (1000*_)]
  omega

theorem spending (x : ClearKeys keep S) (f : Entry V W K → ℕ) :
    tally (Strip.spent keep f) S = tally f S := by
  unfold Seek.tally
  congr 1
  apply List.map_congr_left
  intro b z
  exact if_neg (show ¬keep _ _ from x _ z)

theorem volume_charge (g : b.follow = false) (p : Live P b.toNode)
    (γ : ℕ) (S : Script V W K) :
    1 + volume γ b.scope ≤ (12*γ+11) * tally (weight univ) (b::S) := by
  have h : 0 < b.scope.card := card_pos.mpr ⟨_,p.center⟩
  have v := volume_roof γ h
  rw [tally_cons,mul_add]
  apply le_trans _ (Nat.le_add_right ..)
  simp only [weight,g,Bool.false_eq_true,if_false,portion,inter_univ]
  rw [add_mul] at v ⊢
  omega

theorem adjusted (g : b.follow = false) (p : Live P b.toNode)
    (t : ClearKeys keep (b::S₁)) (q : Device V W) (β R : ℕ) (R₀ : Register V W K)
    (T : Script V W K) :
    300 + (b::(S₁++T)).length*30 + Passage.charge q β R b S₁ R₀ ≤
      pay q β R keep R₀ (b::(S₁++T)) := by
  have m : tariff q β R (b::S₁) b.scope R₀ ≤
      unitRate q β R * (q.base^2 * ((12*q.c.γ+11) * tally (weight univ) (b::S₁)) +
      tally (Strip.spent keep (debit q.c q.base R₀)) (b::S₁)) +
        tally (stamp q.ω q.c.γ) (b::S₁) := by
    rw [spending t]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (volume_charge g p _ _)) _)) _
  rw [← List.cons_append,pay_add]
  simp only [List.length_append,List.length_cons,pay,Passage.charge,mul_add,mul_one,add_mul (1000*_)] at m ⊢
  omega

end
end FastLDMI.Global.Lineup
