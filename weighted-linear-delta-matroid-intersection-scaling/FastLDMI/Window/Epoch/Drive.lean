import FastLDMI.Window.Epoch.Road

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} 
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

variable {d₀ : ℕ} {W : Polar.Change V K} {E₁ : Data (H V) K}

set_option maxHeartbeats 1600000 in
theorem tripper_ok (cfg : Batched.Batch β ε γ N v.len b)
    (u₀ : Axis (H V)) (l₀ : order.Perm v.indices)
    (e : License P Y R t c θ x L u)
    (p : Road P Y R t c θ x L u b d₀ d order j₀ E F y M y₀) :
    let z := tripper v u₀ β cfg.pos P.mate (Reporter.rank order) t c u d j₀ y₀
    let k := Session.rate γ ε N
    Ended P Y R t c θ x L u b d₀ order z.value.1 z.value.2 ∧
      paid v.len b d (spent v.len b k y₀) (spent v.len b k z.value.2)
        (Gain.stock v.len F y.m) (gauge E y t F y₀.doc) (capital b E y t (c-j₀) y₀) z.cost := by
  induction d generalizing j₀ E F y M y₀ with
  | zero =>
    have h := p.bound
    have h₁ : j₀ = u := by
      by_contra z
      have := (p.fits (lt_of_le_of_ne h z)).enough
      omega
    rw [tripper]
    refine ⟨⟨0,E,F,y,M,p,.inl h₁⟩,done v _ _ _ _ ?_⟩
    change 6 ≤ _
    omega
  | succ d ih =>
    rw [tripper]
    by_cases h₁ : j₀ = u
    · rw [if_pos h₁]
      refine ⟨⟨_,_,_,_,_,p,.inl h₁⟩,done v _ _ _ _ ?_⟩
      change 12 ≤ _
      omega
    rw [if_neg h₁]
    have u₁ := lt_of_le_of_ne p.bound h₁
    have a := p.trip.beginAt e.entry
    have h := p.inspect v u₀ (a.cache.active a.active)
    let J₀ := Cab.audit v u₀ (Reporter.rank order) t (c-j₀) y₀
    by_cases j : J₀.value.found = true
    · rw [if_pos j]
      have g := h.truth.not.mp (show J₀.value.found ≠ false from by simp [j])
      refine ⟨⟨_,_,_,_,_,p,.inr g⟩,done v _ _ _ _ ?_⟩
      exact Nat.add_le_add h.limit (show 30 ≤ 40 by omega)
    rw [if_neg j]
    have o : Setup P Y y M t (c-j₀) (θ-j₀) := ⟨a.cache,a.clear,a.active,
      h.truth.mp (Bool.eq_false_iff.mpr j)⟩
    obtain ⟨s,z⟩ := h.predict o
    have w := o.departure z.chosen (o.unit_stride z.chosen.plan) (by have := e.range;omega)
    obtain ⟨r,i⟩ := e.legal u₁ p.trip w
    obtain ⟨q,k⟩ := commit_ok cfg u₀ l₀ p.toReady z w r i
    obtain ⟨a₂,h₀⟩ := @supplement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cfg u₀ l₀ p.toReady z w r i
    obtain ⟨q₀,q₁⟩ := settle_eq v u₀ β cfg.pos P.mate (Reporter.rank order) t y₀ J₀.value 1
    have g := (p.trip.shift (actual w r i)).beginAt e.entry
    rw [←sub_sub,←sub_sub] at g
    obtain ⟨E',x',W,m,u₃,u₄,u₅,u₆⟩ :=
      post_ok v u₀ (Session.rate γ ε N) w g a₂ q (p.fits u₁) i r h₀
        (show 0 ≤ u-j₀-1 by omega) (by have := e.range;omega)
    obtain ⟨g₀,g₁⟩ := ih (p.link w r i q u₃)
    rw [u₅,u₃.names,←sub_sub,←sub_sub] at g₁
    have b₀ := (Gain.state w.motion (z.marks p.promises.marked w)).stock_le
    rw [←v.length_eq] at b₀
    exact ⟨g₀,join b₀ u₄ k q₁ u₆ g₁⟩

end Epoch

end
end FastLDMI.Gliding
