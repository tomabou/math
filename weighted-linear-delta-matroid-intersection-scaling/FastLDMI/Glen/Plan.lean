import FastLDMI.Spring.Main
import FastLDMI.External.Main
import FastLDMI.Armed.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Glen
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

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}


/-- Shared bounds for both orientations of the external arrays. -/
structure Plan (kern : MM.Kernels) (K : Type) [Field K] (v : Axis V) (M β R : ℕ) : Prop where
  large : 3 ≤ M
  log : 6 ≤ R
  bits : v.len.log2+1 ≤ R
  base : v.len ≤ M^2
  dense : Batched.Fuel kern K (M^2) β
  thin : Parcel.Supply kern.thin K (M^2) β

theorem card_le (v : Axis V) (C : Finset V) : C.card ≤ v.len :=
  (card_le_univ _).trans (le_of_eq v.length_eq.symm)

theorem Plan.layout (w : Plan kern K v M β R) (b : M ≤ C.card) :
    Current.Layout kern.thin K v v C M C.card (M^2) β R := by
  have t := w.large
  have n := w.base
  exact ⟨⟨⟨by omega,b,(card_le v _).trans n,one_le_pow₀ (by omega),le_rfl⟩,
     n,le_rfl,by omega,w.thin,w.bits⟩,rfl,by omega,w.log⟩

def radius (M : ℕ) (C D : Finset V) := M^2*C.card + M^3*(C ∩ D).card

structure Old (M R : ℕ) (P Q : Input V K) (D C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) : Prop where
  scope : Scope (Fintype.card V+1) (4*(C ∩ D).card) P Q C D h q L τ
  limited : ∀ i ∈ C, Q.pay i - P.pay i ≤ 4
  marked : Marked P D (inside C) h q L τ ∨ C ⊆ D
  cap : Meter.Cap M C (tree h q τ) (R*M)

theorem Old.root (w : Old M R P Q D C h q L τ) : h ∈ C := w.scope.root

theorem Old.pair (w : Old M R P Q D C h q L τ) : 1 < C.card :=
  one_lt_card.mpr ⟨_,w.scope.forest.toSurface.mate w.root,_,w.root,w.scope.ordinary h w.root⟩

theorem extra_le (w : ∀ i ∈ C, Q.pay i - P.pay i ≤ 4)
    (f : ∀ i ∈ C, i ∉ D → Q.pay i = P.pay i) :
    extra P Q C ≤ ↑(4*(C ∩ D).card : ℕ) := by
  unfold extra
  rw [← sum_subset (inter_subset_left (s₁:=C) (s₂:=D))
    (fun i a b => sub_eq_zero.mpr (f i a (fun g => b (mem_inter.mpr ⟨a,g⟩))))]
  refine (sum_le_sum (g:=fun _ => (4:ℤ)) fun i a => w i (mem_inter.mp a).1).trans ?_
  simp [mul_comm]


end
end FastLDMI.Glen
