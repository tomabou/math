import FastLDMI.Window.Epoch.Loose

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

structure Gate (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (n : ℕ)
    (u : ℤ) : Prop extends License P Y R t c θ x L u where
  normal : Tier.Normal n Y All x
  closed : ∀ {j y M A}, j ≤ u → Trip P Y R t c θ x L j y M A → Closed y.m R

theorem Gate.suffix (e : Gate P Y R t c θ x L n u)
    (p : Trip P Y R t c θ x L j₀ y M A) (a : Tier.Normal n Y All y)
    (k : j₀+l ≤ u) (h : 0 ≤ l) : Gate P Y R t (c-j₀) (θ-j₀) y M n l := by
  refine ⟨⟨p.beginAt e.entry,h,by have := e.range;omega,?_⟩,a,?_⟩
  · intro j z W B D s h q w
    rw [sub_sub,sub_sub] at w
    exact e.legal (by omega) (p.follow q) w
  intro j z W B h q
  exact e.closed (by omega) (p.follow q)

theorem Gate.short (e : Gate P Y R t c θ x L n u) (g : 0 ≤ l) (w : l ≤ u) :
    Gate P Y R t c θ x L n l :=
  ⟨⟨e.entry,g,w.trans e.range,fun h => e.legal (h.trans_le w)⟩,e.normal,
    fun h => e.closed (h.trans w)⟩

theorem Gate.start (e : Gate P Y R t c θ x L n u)
    (p : Layering.Exposed v P Y F n b d fee x a₃ A) (r : R = (· ∈ F)) :
    Gate P Y R t c θ a₃.tree (Polar.basis A*L) n u := by
  subst R
  have w := e.suffix (Trip.align .zero p.shape) (Canopy.normal p.deep)
    (zero_add u).le e.positive
  simpa only [sub_zero] using w

theorem embed (p : Trek P Y R t c θ x L d y M A) :
    Trip P Y R t c θ x L d y M A := by
  induction p with
  | zero => rw [Nat.cast_zero];exact .zero
  | step p w r h ih =>
    rw [Nat.cast_add,Nat.cast_one]
    exact ih.shift (actual w r h)

theorem Gate.reduce (e : Gate P Y R t c θ x L n d) :
    Permit P Y R t c θ x L n d :=
  ⟨⟨e.entry.cache,e.entry.clear,e.entry.active,fun i => incoming e.normal R i 0⟩,
    e.range,fun h q w => e.legal (by omega) (embed q) w⟩

abbrev Output (V K : Type) := ℤ × Store V K × Session.Capsule V K

def Arrived (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (u j : ℤ) :=
  j = u ∨ ∃ z M A, Trip P Y R t c θ x L j z M A ∧ ¬ Stopped z.m (tight z.q z.B) t

structure Finished (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (n : ℕ) (u : ℤ) (κ : ℕ) (out : Output V K) : Prop where
  bound : out.1 ≤ u
  arrived : Arrived P Y R t c θ x L u out.1
  normal : Tier.Normal n Y All out.2.1
  history : ∃ M A, Trip P Y R t c θ x L out.1 out.2.1 M A ∧ Action A κ out.2.2

variable {out : Output V K}

theorem Finished.weaken (p : Finished P Y R t c θ x L n u κ out) (e : κ ≤ k₁) :
    Finished P Y R t c θ x L n u k₁ out := by
  obtain ⟨v,a,g,M,A,q,h⟩ := p
  exact ⟨v,a,g,M,A,q,h.weaken e⟩

theorem Finished.early (p : Finished P Y R t c θ x L n u κ out) (h : out.1 ≠ u)
    (e : u ≤ l) : Finished P Y R t c θ x L n l κ out :=
  ⟨p.bound.trans e,.inr (p.arrived.resolve_left h),p.normal,p.history⟩

end Epoch

end
end FastLDMI.Gliding
