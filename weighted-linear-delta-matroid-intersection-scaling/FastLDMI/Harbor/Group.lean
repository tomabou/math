import FastLDMI.Harbor.Fixed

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

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


/-- A subset of the old components, with one local transformation per
component. Only F and H affect the running state. -/
structure Group (M : ℕ) (D : Finset V) (P Q : Input V K) (C : Finset V) (x : Store V K) (L : Matrix V V K)
    (G : Finset V) (F : V → Store V K) (H : Matrix V V K) (Y Z : V → Matrix V V K) : Prop where
  sub : G ⊆ sons C x.m
  fixed : ∀ i ∈ G, Fixed M D P Q (part C x.m i) i x.q L (x.nodes i) (F i) (Y i) (Z i)
  confined : Stays (zone C x.m G) H
  columns : ∀ j ∈ C, x.m j ∈ G → ∀ i, H i j = Z (x.m j) i j

def answers (F : V → Store V K) (Z : V → Matrix V V K) :=
  fun i => answer (F i) (Z i)

namespace Group

theorem empty (M : ℕ) (D : Finset V) (P Q : Input V K) (C : Finset V) (x : Store V K) (L : Matrix V V K)
    (F : V → Store V K) : Group M D P Q C x L ∅ F 1 (fun _ => 1) (fun _ => 1) :=
  ⟨empty_subset _,fun i v => (notMem_empty _ v).elim,stays_one,
    fun i _ v => (notMem_empty _ v).elim⟩

theorem add (r : Group M D P Q C x L G F H Y₂ Z₂)
    (a : h ∈ sons C x.m) (p : h ∉ G)
    (d : Fixed M D P Q (part C x.m h) h x.q L (x.nodes h) y N H₁) :
    Group M D P Q C x L (insert h G) (Function.update F h y)
      (H*H₁) (Function.update Y₂ h N) (Function.update Z₂ h H₁) := by
  refine ⟨insert_subset a r.sub,?_,?_,?_⟩
  · intro i t
    rcases mem_insert.mp t with rfl|b
    · simpa only [Function.update_self] using d
    have v : i ≠ h := fun e => p (e ▸ b)
    simp only [Function.update_of_ne v];exact r.fixed i b
  · rw [zone_insert]
    exact (Atlas.widen r.confined subset_union_right).mul
      (Atlas.widen d.localMap subset_union_left)
  intro j u w i
  by_cases s : x.m j = h
  · rw [s,Function.update_self]
    exact Crest.on_left r.confined d.localMap.1 (zone_disjoint p) (mem_part.mpr ⟨u,s⟩) i
  rw [Crest.on_right d.localMap (fun k => s (mem_part.mp k).2),Function.update_of_ne s]
  exact r.columns _ u ((mem_insert.mp w).resolve_left s) _
end Group


end
end FastLDMI.Harbor
