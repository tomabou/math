import FastLDMI.Window.Epoch.Batch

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

open Canopy Tier.Sectional Conform
variable {h : V} {q : V → ℤ} {C : Finset V} {p : Twig V K} {d₁ : ℕ}

open Flight (Action)
variable {a₃ : Layering.View V K} {fee : ℕ} {k₁ : ℕ}

variable {out : Output V K} {o₀ : Result (Output V K)} {u₁ : Flight.Output V K}

open Numeric.Dispatch

def stages (n : ℕ) (u : ℤ) := min u.toNat (n+1)

def select (v : Axis V) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :=
  if u ≤ (v.len+1 : ℕ) then short v (v.sum v) β h mate owner F t c u.toNat x
  else long v (v.sum v) β h mate owner F t c u x

def travel (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :=
  let d := stages v.len u
  let j := Flight.lookup d d
  let q := select v β (Nat.succ_pos j.value) mate owner F t c u x
  (⟨q.value,j.cost+q.cost+steps [
      .read,.read,.read,.read,.add,.jump,.read,.jump,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.add,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ :
    Result (Output V K))

theorem repr (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    travel v β mate owner F t c u x =
    let d := stages v.len u
    let j := Flight.lookup d d
    let q := select v β (root_pos d) mate owner F t c u x
    ⟨q.value,j.cost+q.cost+80⟩ := by
  let d := stages v.len u
  exact congrArg (fun i : ℕ =>
    let q := select v β (Nat.succ_pos i) mate owner F t c u x
    (⟨q.value,(Flight.lookup d d).cost+q.cost+80⟩ : Result (Output V K)))
    ((Flight.lookup_ok d d).1.trans (min_eq_right (Nat.sqrt_le_self d)))

theorem select_ok (cfg : Batched.Batch β ε γ N v.len b)
    (e : Gate P Y (· ∈ F) t c θ x L n u) (h : stages v.len u ≤ b*b) :
    let a := select v β cfg.pos P.mate Y.owner F t c u x
    let k := tax v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n u k a.value ∧ a.cost ≤ k := by
  have u₁ := e.positive
  unfold stages at h
  unfold select
  split
  next g =>
    have a := Int.toNat_of_nonneg u₁
    have e' : Gate P Y (· ∈ F) t c θ x L n u.toNat := by rw [a];exact e
    have r := short_ok cfg (v.sum v) e' (by omega)
    rw [a] at r
    exact r
  next => exact long_ok cfg (v.sum v) e (by omega)

def rate (γ ε : ℝ) (N : ℕ) := 60 * Flight.price γ ε N

theorem travel_ok (f : Flight.Fleet β ε γ) (m : v.len ≤ N)
    (e : Gate P Y (· ∈ F) t c θ x L n u) :
    let z := travel v β P.mate Y.owner F t c u x
    let k := rate γ ε N * (v.len+1)^2 * root (stages v.len u)
    Finished P Y (· ∈ F) t c θ x L n u (k-80) z.value ∧ z.cost + 80 ≤ k := by
  let d := stages v.len u
  have w : d ≤ v.len+1 := min_le_right _ _
  obtain ⟨r,t⟩ := select_ok (Flight.Fits f m w) e (Nat.lt_succ_sqrt d).le
  have q := cheap v.len _ N (Flight.tariff γ ε N) m (root_pos d)
  have p := (Flight.lookup_ok d d).2
  rw [repr]
  dsimp only
  rw [show rate γ ε N * (v.len+1)^2 * root (stages v.len u) =
    60*Flight.unitFee N v.len (root d) (Flight.tariff γ ε N) by
      unfold rate Flight.price Flight.unitFee;dsimp only [d];ring]
  change 4+12*(v.len+1)+tax v.len (root d) (Queue.cost γ ε (4*(N+1)))+80+80 ≤ _ at q
  refine ⟨r.weaken ?_,?_⟩
  · omega
  have p' : (Flight.lookup (stages v.len u) (stages v.len u)).cost ≤ 4+12*d := p
  omega

end Epoch

end
end FastLDMI.Gliding
