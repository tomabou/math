import FastLDMI.Window.Epoch.Tax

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

def long (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :=
  let o := Layering.orient v β h owner F v.len x
  let y := cross v u₀ β h mate t c u o.value.tree o.value.raw o.value.order
  let z := terminal v β h owner F v.len o.value y.value
  (⟨z.value,o.cost+y.cost+z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩ : Result (Output V K))

def short (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :=
  let o := Layering.orient v β h owner F d x
  let y := ride v u₀ β h mate t c d o.value.tree o.value.raw o.value.order
  let z := terminal v β h owner F y.value.1 o.value (extend y.value)
  (⟨z.value,o.cost+y.cost+z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩ : Result (Output V K))

theorem long_ok (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (e : Gate P Y (· ∈ F) t c θ x L n u) (h : v.len+1 ≤ b*b) :
    let a := long v u₀ β cfg.pos P.mate Y.owner F t c u x
    let k := tax v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n u k a.value ∧ a.cost ≤ k := by
  let fee := Queue.cost γ ε N
  let w := Layering.orient v β cfg.pos Y.owner F v.len x
  let y := cross v u₀ β cfg.pos P.mate t c u w.value.tree w.value.raw w.value.order
  let z := terminal v β cfg.pos Y.owner F v.len w.value y.value
  obtain ⟨⟨A,q⟩,m⟩ := Layering.orient_ok cfg e.entry.cache (e.closed e.positive .zero)
    (fun i => incoming e.normal _ i v.len) (by omega)
  have g := e.start q rfl
  have p : Loaded v Y (· ∈ F) w.value.order (depth v.len) w.value.tree w.value.raw :=
    ⟨q.ordered,q.alt,q.high,fun i h => enlarge v g.entry.cache ((q.deep i).depth h)⟩
  obtain ⟨a,o⟩ := cross_ok cfg u₀ g.toLicense p (fun i => incoming g.normal _ i 0) h
  obtain ⟨r,t⟩ := terminal_ok cfg e q a (final_level v g (out:=y.value) a) (by omega)
  have s := due v.len b fee
  refine ⟨r.weaken ?_,?_⟩
  · unfold Session.rate
    dsimp only [fee] at s
    omega
  change w.cost + y.cost + z.cost + 60 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add m o) t) _).trans
    ((Nat.le_add_right _ _).trans s)

theorem short_ok (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (e : Gate P Y (· ∈ F) t c θ x L n d) (h : d ≤ b*b) :
    let a := short v u₀ β cfg.pos P.mate Y.owner F t c d x
    let k := tax v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n d k a.value ∧ a.cost ≤ k := by
  let fee := Queue.cost γ ε N
  let w := Layering.orient v β cfg.pos Y.owner F d x
  let y := ride v u₀ β cfg.pos P.mate t c d w.value.tree w.value.raw w.value.order
  let z := terminal v β cfg.pos Y.owner F y.value.1 w.value (extend y.value)
  obtain ⟨⟨A,q⟩,m⟩ := Layering.orient_ok cfg e.entry.cache (e.closed e.positive .zero)
    (fun i => incoming e.normal _ i d) h
  have g := e.start q rfl
  have p : Loaded v Y (· ∈ F) w.value.order d w.value.tree w.value.raw :=
    ⟨q.ordered,q.alt,q.high,fun i => (q.deep i).depth⟩
  obtain ⟨a,o⟩ := ride_ok cfg u₀ g.reduce p h
  obtain ⟨a',p'⟩ := small g (u₁:=y.value) a
  obtain ⟨r,t⟩ := terminal_ok cfg e q (out:=extend y.value) a' p' (a.bound.trans h)
  have s := light v.len b fee
  refine ⟨r.weaken ?_,?_⟩
  · unfold Session.rate
    dsimp only [fee] at s
    omega
  change w.cost + y.cost + z.cost + 60 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add m o) t) _).trans
    ((Nat.le_add_right _ _).trans s)

end Epoch

end
end FastLDMI.Gliding
