import FastLDMI.Window.Epoch.Bound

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

theorem portion (C : Finset V) (m : V → V) (i : V) :
    (· ∈ Crown.part C m i) = Arbor.region (· ∈ C) m (m i) := by
  ext j
  exact Crown.mem

theorem smaller {a : Bed V K} {A₁ : Polar.Change V K}
    (w : Tier.Branch P (· ∈ C) h q L l f a A₁) (i : V) :
    (Crown.part C a.m i).card < C.card := by
  apply card_lt_card
  refine ⟨Crown.inside,fun s => ?_⟩
  obtain ⟨j,e,p⟩ := w.split
  exact p ((Crown.mem.mp (s e)).2.trans (Crown.mem.mp (s w.center)).2.symm)

theorem saturate (w : Tier.Stored P Y (· ∈ C) h q L p)
    (e : Deep Y order d C h p X) (a : C.card ≤ d) (d₁ : ℕ) :
    Deep Y order d₁ C h p X := by
  induction d₁ generalizing C h q L p X d with
  | zero => exact .zero
  | succ d₁ ih =>
    cases w with
    | point => exact .closed fun _ _ _ _ v => by contradiction
    | pair => exact .closed fun _ _ _ _ v => by contradiction
    | held b => exact .closed fun _ _ _ _ _ => b.owner
    | fork b kids =>
      cases e with
      | zero =>
        have := card_pos.mpr (show C.Nonempty from ⟨h,b.center⟩)
        omega
      | closed v => exact .closed v
      | fork r t u z =>
        refine .fork r t u fun i v => ?_
        have k := kids _ v
        rw [←portion] at k
        exact ih k (z _ v) (Nat.le_of_lt_succ ((smaller b i).trans_le a))

theorem shorten (w : Tier.Stored P Y (· ∈ C) h q L p)
    (e : Slack n Y d (· ∈ C) h p) (a : C.card ≤ d₁) :
    Slack n Y d₁ (· ∈ C) h p := by
  induction d₁ generalizing C h q L p d with
  | zero =>
    cases w with
    | point => exact .done .point
    | pair => exact .done .pair
    | fork b | held b =>
      have := card_pos.mpr (show C.Nonempty from ⟨h,b.center⟩)
      omega
  | succ d₁ ih =>
    cases e with
    | done v => exact .done v
    | next g z =>
      cases w with
      | held b => exact (g b.owner).elim
      | fork b kids =>
        refine .next g fun i v => ?_
        rw [←portion]
        have t₀ := kids _ v
        have t₁ := z _ v
        rw [←portion] at t₀ t₁
        exact ih t₀ t₁ (Nat.le_of_lt_succ ((smaller b i).trans_le a))

theorem enlarge (v : Axis V) (s : Tier.Cache P Y All x L)
    (e : Deep Y order v.len (Canopy.cut x.m i) (x.m i) (x.nodes (x.m i)) X) :
    Deep Y order d (Canopy.cut x.m i) (x.m i) (x.nodes (x.m i)) X := by
  have z := s.stored i trivial
  rw [closed_clan (closed_all x.m) (show All i from trivial),←as_clan] at z
  exact saturate z e (by rw [v.length_eq];apply card_le_univ) _

theorem truncate (v : Axis V) (s : Tier.Cache P Y All x L) (e : Before n Y R x i d) :
    Before n Y R x i v.len := by
  have z := s.stored i trivial
  have h := e.loose
  rw [closed_clan (closed_all x.m) (show All i from trivial)] at z
  rw [←as_clan] at z h
  refine ⟨?_,e.still⟩
  rw [←as_clan]
  exact shorten z h (by rw [v.length_eq];apply card_le_univ)

end Epoch

end
end FastLDMI.Gliding
