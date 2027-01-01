import FastLDMI.Fir.Main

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


structure Whole (M R : ℕ) (P Q : Input V K) (D : Finset V) (x : Store V K)
    (L : Matrix V V K) : Prop where
  forest : Forest P (inside univ) x L
  normal : Tier.Normal (Fintype.card V+1) .empty (inside univ) x
  raise : Raise P Q (inside univ)
  cap : Meter.Cap M univ x (R*M)
  single : ∀ i, P.mate i = i → Q.pay i = P.pay i
  parity : ∀ i, (Q.pay i - P.pay i) % 2 = (Q.pay (P.mate i) - P.pay (P.mate i)) % 2
  closed : ∀ i, P.mate i ∈ D ↔ i ∈ D
  fixed : ∀ i, i ∉ D → Q.pay i = P.pay i
  limited : ∀ i, Q.pay i - P.pay i ≤ 4
  marked : ∀ i ∈ sons univ x.m,
    Marked P D (inside (part univ x.m i)) i x.q L (x.nodes i) ∨ univ ⊆ D

namespace Whole
variable (g : Whole M R P Q D x L) (u : h ∈ sons univ x.m)
include g u

theorem branch : Arbor.Real P (inside (part univ x.m h)) h x.q L (x.nodes h) := by
  have p := g.forest.stored h (mem_univ h)
  rw [(mem_sons.mp u).2,← part_def] at p
  exact p

theorem clipped : Tier.Clipped (Fintype.card V+1) .empty (inside (part univ x.m h))
    h (x.nodes h) := by
  have p := g.normal h (mem_univ h)
  rw [(mem_sons.mp u).2,← part_def] at p
  exact p

theorem within : Raise P Q (inside (part univ x.m h)) :=
  {g.raise with more := fun i _ => g.raise.more i (mem_univ i)}

theorem active (z : P.mate h ≠ h) :
    Old M R P Q D (part univ x.m h) h x.q L (x.nodes h) := by
  have n : ∀ i ∈ part univ x.m h, P.mate i ≠ i := by
    intro i b t
    have k := g.forest.toSurface.single (mem_univ i) t
    have : i = h := k.symm.trans (mem_part.mp b).2
    exact z (this ▸ t)
  have v := fun i (_ : i ∈ part univ x.m h) => g.limited i
  have p := fun i (_ : i ∈ part univ x.m h) => g.fixed i
  exact ⟨⟨g.branch u,g.clipped u,n,Nat.lt_succ_of_le (card_le_univ _),g.within u,
    fun i _ => g.parity i,fun i _ => g.closed i,p,extra_le v p⟩,v,
    (g.marked h u).imp_right (fun s => (Small.smaller ..).trans s),
    (Balance.before g.forest.toSurface).limit g.cap u⟩

theorem unchanged (z : P.mate h = h) (i : V) (a : i ∈ part univ x.m h) :
    Q.pay i = P.pay i := by
  have e := g.forest.toSurface.isolated (mem_univ h) z (mem_univ i)
    ((mem_part.mp a).2.trans (mem_sons.mp u).2.symm)
  exact e.symm ▸ g.single h z

end Whole


end
end FastLDMI.Dell
