import FastLDMI.Dell.Gather

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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


open Orchard
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


/-- Invariants on the global store. The new basis is a witness only. -/
structure Converted (M : ℕ) (D : Finset V) (P Q : Input V K) (x y : Store V K) (L N : Matrix V V K) :
    Prop where
  repair : Repaired id All P Q x y L N
  normal : Tier.Normal (Fintype.card V+1) .empty All y
  shift : stable M univ x y
  roots : ∀ i, x.m (y.m i) = x.m i
  single : ∀ i, P.mate i = i → y.q i = x.q i
  audit : ∃ F Z Y, y = joined univ x (answers F Z) ∧
    Children (Fintype.card V+1) P Q univ x L (answers F Z) Y ∧
    ∀ i ∈ sons univ x.m, Brook.Audit M P Q D (part univ x.m i) i x.q L (x.nodes i) (F i)

theorem whole (g : Whole M R P Q D x L)
    (d : Harbor.Group M D P Q univ x L (sons univ x.m) F H Y₂ Z₂)
    (s : Singles P x (sons univ x.m) F) :
    Converted M D P Q x (joined univ x (answers F Z₂)) L (blockMap x.m Y₂) := by
  have r := d.children g.forest g.raise
  have a := d.solved g.forest g.raise fullSpan
  have n := r.normal
  have y := (Balance.after r).shift (Balance.before g.forest.toSurface) d.shifts
  rw [univAll] at a n
  rw [Small.start,all_expand] at y
  refine ⟨a,n,y,?_,?_,⟨F,Z₂,Y₂,rfl,r,fun i h => (d.fixed i h).audit⟩⟩
  · intro i
    have z := r.fixed (mem_univ i)
    exact r.refines (mem_univ _) (mem_univ _) z
  intro i p
  change (F (x.m i)).q i = x.q i
  have z := g.forest.toSurface.single (mem_univ i) p
  rw [z]
  exact s i (mem_sons.mpr ⟨mem_univ _,z⟩) p

theorem gathered (g : Whole M R P Q D x L) (a : On P univ L A)
    (u : Collection v M R β P Q D x L (sons univ x.m) (A,A) p₁ n) :
    ∃ N Z₂,
      Converted M D P Q x (joined univ x (answers p₁.val.1 Z₂)) L N ∧
      p₁.val.2.1 = Table.inBasis N (-Q.mat) ∧
      (p₁.time:ℤ) ≤ ↑n + (Fir.tariff β R:ℤ)*debit M R (3*R) D univ x
        (joined univ x (answers p₁.val.1 Z₂)) := by
  obtain ⟨H,Y,Z₂,k,e⟩ := u.row.valid
  refine ⟨blockMap x.m Y,Z₂,whole g k u.one,
    all_on (k.table g.forest g.raise a e),?_⟩
  have y := u.row.cost
  rw [Water.sum_budget (k.children g.forest g.raise),Small.start,all_expand] at y
  exact y


end
end FastLDMI.Dell
