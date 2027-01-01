import FastLDMI.Window.Ride.Fare

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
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

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}

theorem drive_ok (cfg : Batched.Batch β ε γ N v.len b)
    (u₀ : Axis (H V)) (l : order.Perm v.indices)
    (e : Permit P Y R t c θ x L n k₀) (g : a₀+d = k₀)
    (p : Vehicle P Y R t c θ x L b order a₀ d E F y y₀) :
    let z := drive v u₀ β cfg.pos P.mate (Reporter.rank order) t d (c-a₀) y₀
    let k := Session.rate γ ε N
    Ends P Y R t c θ x L b order a₀ d z.value.1 z.value.2 ∧
      fare v.len b d (spent v.len b k y₀) (spent v.len b k z.value.2)
        (Gain.stock v.len F y.m) (capital b E y t (c-a₀) y₀) z.cost := by
  induction d generalizing a₀ E F y y₀ with
  | zero =>
    rw [drive]
    refine ⟨⟨le_rfl,E,F,y,p,.inl rfl⟩,last_paid _ _ _ _ _ ?_⟩
    change 5 ≤ _
    omega
  | succ d ih =>
    obtain ⟨M,f⟩ := p.treks
    have a := f.entry e.entry
    have h := p.inspect v u₀ (a.cache.active a.active)
    rw [drive]
    let J₀ := Cab.audit v u₀ (Reporter.rank order) t (c-a₀) y₀
    by_cases j : J₀.value.found = true
    · rw [if_pos j]
      have u := h.truth.not.mp (show J₀.value.found ≠ false from by simp [j])
      exact ⟨⟨Nat.zero_le _,E,F,y,p,.inr u⟩,last_paid _ _ _ _ _ (Nat.add_le_add_right h.limit 20)⟩
    rw [if_neg j]
    have o : Setup P Y y M t (c-a₀) (θ-a₀) := ⟨a.cache,a.clear,a.active,
      h.truth.mp (Bool.eq_false_iff.mpr j)⟩
    obtain ⟨s,z⟩ := h.predict o
    have w := o.departure z.chosen (o.unit_stride z.chosen.plan) (by have := e.range; omega)
    obtain ⟨r,i⟩ := e.legal (by omega) f w
    obtain ⟨x₀,h₀⟩ := commit_ok cfg u₀ l p.toReady z w r i
    let D := J₀.value.answer
    let y₁ := (commit v u₀ β cfg.pos P.mate (Reporter.rank order) t y₀ J₀.value 1).value
    have u : Vehicle P Y R t c θ x L b order (a₀+1) d
        (display (stage P.mate y D 1) t) (Gain.full D) (move P.mate y D 1) y₁ := by
      refine ⟨x₀.ready,x₀.changed.turns.trans (congrArg (·+1) p.turns),Tier.moved P.mate y M D 1,?_⟩
      rw [show y₁.ledger.operator (move P.mate y D 1).m = _ from x₀.changed.operator]
      exact f.step w r i
    have b₀ := (Gain.state w.motion (z.marks p.promises.marked w)).stock_le
    rw [←v.length_eq] at b₀
    have y₂ := ih (by omega) u
    rw [Nat.cast_add,Nat.cast_one,←sub_sub] at y₂
    exact ⟨y₂.1.join,fare_step b₀ h₀ y₂.2⟩

end Ride

end
end FastLDMI.Gliding
