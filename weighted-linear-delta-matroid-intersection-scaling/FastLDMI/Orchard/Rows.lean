import FastLDMI.Orchard.Depth

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Orchard
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}

variable {w : Work V K}


abbrev Family (V K : Type) := (V → Store V K) × Ink V K

structure Ready (M R level : ℕ) (P Q : Input V K) (D C : Finset V) (x : Store V K)
    (B : Matrix V V K) (G : Finset V) (n : ℕ) (X : Ink V K) : Prop where
  labels : G ⊆ sons C x.m
  old : ∀ i ∈ G, Old M R P Q D (part C x.m i) i x.q B (x.nodes i)
  size : ∀ i ∈ G, (part C x.m i).card ≤ n
  fits : ∀ i ∈ G, Fits M level D (part C x.m i)
  on : ∀ i ∈ G, On P (part C x.m i) B X.1

theorem Ready.mono (a : Ready M R level P Q D C x B G n X₀) (g : J ⊆ G) :
    Ready M R level P Q D C x B J n X₀ :=
  ⟨g.trans a.labels,fun i t => a.old i (g t),fun i t => a.size i (g t),
    fun i t => a.fits i (g t),fun i t => a.on i (g t)⟩

structure Row (v : Axis V) (M R level rate : ℕ) (P Q : Input V K) (D C : Finset V)
    (x : Store V K) (B : Matrix V V K) (G : Finset V) (n : ℕ) (X : Ink V K)
    (u : Pulse (Family V K)) (a : ℕ) : Prop where
  valid : ∃ H Y Z, Harbor.Group M D P Q C x B G u.val.1 H Y Z ∧ Sent v n H X u.val.2
  cost : (u.time:ℤ) ≤ (a:ℤ) + (rate:ℤ)*budget M R level D C x G u.val.1

theorem Row.replace {p₀ p₁ : Pulse (Family V K)}
    (a : Row v M R level rate P Q D C x B G n X₀ p₀ k)
    (u : p₁.val = p₀.val) (d : p₁.time ≤ p₀.time + m) (b : k + m ≤ t) :
    Row v M R level rate P Q D C x B G n X₀ p₁ t := by
  constructor
  · rw [u];exact a.valid
  rw [u]
  have := a.cost
  omega

def launch (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (i : V)
    (z : Family V K) := do
  let μ ← ref x.m
  let J ← Small.Code.sub v C μ i
  let q ← ref x.q
  let a ← ref x.nodes
  let τ ← Pulse.read a i
  let Y ← Pulse.snd z
  let u ← w J i q τ Y
  let y ← Pulse.fst u
  let Z ← Pulse.snd u
  let F ← Pulse.fst z
  let F' ← put F i y
  Pulse.join F' Z

def append (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (i : V)
    (p : Pulse (Family V K)) := do
  let z ← p
  launch v w C x i z


end
end FastLDMI.Orchard
