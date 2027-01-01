import FastLDMI.Balance.Keep

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Balance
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

open Meter
variable {p₀ : V} {w₀ : Answer V K} {X : V → Twig V K} {Y₃ : V → Matrix V V K}


structure Parts (C : Finset V) (μ : V → V) (y : Store V K) (F : V → Store V K) : Prop where
  inside : ∀ i ∈ C, μ i ∈ sons C μ
  holds : ∀ i ∈ sons C μ, Keep (part C μ i) C (F i) y

def old (x : Store V K) (j : V) := Small.tree j x.q (x.nodes j)

theorem before (s : Surface P (inside C) x.toBed L) : Parts C x.m x (old x) :=
  ⟨fun _ => source s, fun i _ => old_piece _ _ i⟩

theorem after (w : Children n P Q C x L S Y₂) :
    Parts C x.m (Small.start C x S) (fun i => (S i).out) :=
  ⟨fun _ => source w.old.toSurface,fun i _ => new_piece w i⟩

namespace Parts
variable (d₀ : Parts C μ y F)
include d₀

theorem total {U : Type} [AddCommMonoid U] (φ : V → U) :
    (∑ i ∈ sons C μ, ∑ j ∈ part C μ i, φ j) = ∑ j ∈ C, φ j :=
  sum_fiberwise_of_maps_to d₀.inside φ

theorem reserves (M : ℕ) (D : Finset V) :
    (∑ i ∈ sons C μ, reserve M D (part C μ i) (F i)) = reserve M D C y := by
  unfold reserve
  rw [← d₀.total (coin M D C y)]
  exact sum_congr rfl fun i g => sum_congr rfl fun j t =>
    congrArg (fun a => debt D M (List.tail a)) ((d₀.holds i g).stack t)

theorem values (M n R : ℕ) :
    (∑ i ∈ sons C μ, value M n R (part C μ i) (F i)) = value M n R C y := by
  unfold value Meter.energy
  conv_rhs => rw [← d₀.total]
  refine sum_congr rfl fun i g => sum_congr rfl fun j u => ?_
  obtain ⟨_,v,w⟩ := same (d₀.holds i g) (smaller ..) u M R
  rw [v,w]

theorem limit (p : Cap M C y n) (t : i ∈ sons C μ) : Cap M (part C μ i) (F i) n := by
  intro j w
  rw [(same (d₀.holds i t) (smaller ..) w M 0).1]
  exact p _ (smaller _ _ _ w)

theorem top_eq (g : i ∈ sons C μ) {p r : V} (u : p ∈ part C μ i) (t : r ∈ part C μ i) :
    joint (top M (part C μ i) (F i)) p r = joint (top M C y) p r := by
  have e := (same (d₀.holds i g) (smaller ..) u M 0).1
  unfold above at e
  rw [top_joint _ _ u,top_joint _ _ (smaller _ _ _ u),equal_at (d₀.holds i g) u t,e]

theorem shift {F' : V → Store V K} (d₁ : Parts C μ x F')
    (a : ∀ i ∈ sons C μ, Shift (part C μ i) (top M (part C μ i) (F' i))
      (top M (part C μ i) (F i)) 0) : Shift C (top M C x) (top M C y) 0 := by
  intro i r j s
  have g := d₀.inside i r
  have v : i ∈ part C μ (μ i) := mem_part.mpr ⟨r,rfl⟩
  by_cases t : j ∈ part C μ (μ i)
  · rw [← d₀.top_eq g v t,← d₁.top_eq g v t]
    exact a _ g _ v _ t
  rw [top_joint M y r,outside (d₀.holds _ g) v s t,min_eq_left (rank_nonneg ..),add_zero]
  exact joint_nonneg ..

end Parts


end
end FastLDMI.Balance
