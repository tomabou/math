import FastLDMI.Harbor.Probe

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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


def stable (M : ℕ) (C : Finset V) (x y : Store V K) :=
  Meter.Shift C (Meter.top M C x) (Meter.top M C y) 0

structure Fixed (M : ℕ) (D : Finset V) (P Q : Input V K) (C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K)
    (y : Store V K) (N H : Matrix V V K) : Prop where
  solved : Solved (Fintype.card V+1) P Q C h q L τ (answer y H) N
  shift : stable M C (Small.tree h q τ) y
  localMap : Stays C H
  audit : Brook.Audit M P Q D C h q L τ y

theorem Fixed.turn (g : Fixed M D P Q C h q L τ y N H) : Rotates C L N H :=
  ⟨g.localMap,g.solved.rotated⟩

theorem Fixed.renamed (g : Fixed M D P Q C h q L τ y N H) (t : i ∈ C) :
    y.m i ∈ C := g.solved.forest.internal t

def zone (C : Finset V) (μ : V → V) (G : Finset V) :=
  C.filter fun i => μ i ∈ G

@[simp] theorem in_zone : i ∈ zone C μ G ↔ i ∈ C ∧ μ i ∈ G := mem_filter

theorem zone_sub : zone C μ G ⊆ C := filter_subset ..

theorem zone_disjoint (p : h ∉ G) : Disjoint (part C μ h) (zone C μ G) := by
  rw [disjoint_left]
  intro i s t
  exact p ((mem_part.mp s).2 ▸ (in_zone.mp t).2)

theorem zone_insert : zone C μ (insert h G) = part C μ h ∪ zone C μ G := by
  ext i;simp only [in_zone,mem_part,mem_union,mem_insert];tauto

theorem zone_all (z : Surface P (inside C) b L) : zone C b.m (sons C b.m) = C :=
  Subset.antisymm zone_sub (fun _ t => in_zone.mpr ⟨t,source z t⟩)

theorem zone_off (z : Surface P (inside C) b L) (h : V) :
    zone C b.m ((sons C b.m).erase h) = C \ part C b.m h := by
  ext i
  by_cases t : i ∈ C
  · simp [t,source z t]
  simp [t]


end
end FastLDMI.Harbor
