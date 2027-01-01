import FastLDMI.Window.Flight.Connect

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}

variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}variable {u₁ u₂ : Session.Capsule V K}
variable {out out' : Output V K} {a₁ : Layering.View V K} {fee : ℕ}

open Numeric.Dispatch

theorem runs_ok (f : Fleet β ε γ) (m : v.len ≤ N)
    (e : PermitAll P Y (· ∈ F) t c θ x L n d)
    (u : d ≤ a₀+(v.len+1)) (h : d ≤ (v.len+1)*(k₀+1)) (w : d ≤ b) :
    let y := runs v β P.mate Y.owner F t a₀ c d x
    let k := series γ ε N v.len b * (k₀+1)
    Finished P Y (· ∈ F) t c θ x L n d k y.value ∧ y.cost ≤ k := by
  let k := series γ ε N v.len b
  induction a₀ generalizing c θ x L d k₀ with
  | zero =>
    obtain ⟨p,l⟩ := bySize_ok f m e (by omega) w
    have a : k ≤ k*(k₀+1) := Nat.le_mul_of_pos_right _ (by omega)
    change _ + 80 ≤ k at l
    rw [runs]
    exact ⟨p.weaken ((Nat.sub_le _ _).trans a),le_trans (Nat.add_le_add_left
      (show 16 ≤ 80 by decide) _) (l.trans a)⟩
  | succ q ih =>
    let g := min d (v.len+1)
    let y := bySize v β P.mate Y.owner F t c g x
    have gd : g ≤ d := min_le_left _ _
    obtain ⟨p,l⟩ := bySize_ok f m (e.short gd) (min_le_right _ _) (gd.trans w)
    change Finished _ _ _ _ _ _ _ _ _ _ (k-80) y.value at p
    change y.cost+80 ≤ k at l
    rw [runs]
    by_cases j : y.value.1 = g ∧ g < d
    · rw [if_pos j]
      obtain ⟨M,A,z,a,r⟩ := p.start e j.1 gd
      have gl := j.2
      have r₀ : g = v.len+1 := min_eq_right (by unfold g at gl;omega)
      rw [Nat.mul_succ] at h
      cases k₀ with
      | zero => rw [Nat.mul_zero] at h;omega
      | succ i =>
        obtain ⟨z',w'⟩ := ih r (by omega) (k₀:=i) (by omega) (by omega)
        change _ ≤ k*(i+1) at w'
        have end₀ := p.join j.1 gd A z a z'
        have a₀ : k*(i+1+1) = k*(i+1) + k := Nat.mul_succ k _
        refine ⟨end₀.weaken ?_,?_⟩
        · change k-80 + k*(i+1)+5 ≤ k*(i+1+1)
          omega
        change y.cost + (runs v β P.mate Y.owner F t q (c-g) (d-g) y.value.2.1).cost + 60 ≤ k*(i+1+1)
        omega
    rw [if_neg j]
    have y' : Finished P Y (· ∈ F) t c θ x L n d (k-80) y.value := by
      rcases gd.eq_or_lt with v|v
      · rw [←v]; exact p
      exact p.early (fun r => j ⟨r,v⟩) gd
    have a : k ≤ k*(k₀+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨y'.weaken ((Nat.sub_le _ _).trans a),le_trans
      (Nat.add_le_add_left (show 60 ≤ 80 by decide) _) (l.trans a)⟩

end Flight

end
end FastLDMI.Gliding
