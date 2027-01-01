import FastLDMI.Crest.Area

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)


variable {ρ : List (Event V K)}

theorem stays_map (l₀ : Shear.Legal C o) (b : Bool) : Stays C (Shear.map b o) := by
  have v (j : V) (u : j ∉ C) : Shear.dir b o j = 0 := by
    have e : o.row j = 0 := by by_contra z; exact u (l₀.scope (l₀.support j z))
    simp [Shear.dir,e]
  have u (j : V) (e : j ∉ C) (i : V) : Shear.map b o i j = (1 : Matrix V V K) i j := by
    simp [Shear.map,Shear.add,Shear.bump,v _ e]
  refine ⟨?_,fun _ => u _⟩
  intro i j t
  by_cases g : i = j
  · rw [g]
  by_cases h : i = o.hub
  · have k : j ∈ C := by by_contra y; exact t (by rw [u j y,Matrix.one_apply_ne g])
    subst i
    exact iff_of_true (l₀.scope l₀.hub) k
  exact (t (by simp [Shear.map,Shear.add,Shear.bump,h,Matrix.one_apply_ne g])).elim

theorem action_cons (o : Event V K) (ρ : List (Event V K)) :
    Ridge.action true (o::ρ) = Ridge.action true ρ * (Veil.act o)⁻¹ := by
  simp [Ridge.action,Matrix.mul_inv_rev]

theorem stays_act (l₀ : Shear.Legal C o) : Stays C (Veil.act o) := by
  rw [← Shear.map_false l₀.on]; exact stays_map l₀ _

theorem stays_inv (l₀ : Shear.Legal C o) : Stays C (Veil.act o)⁻¹ := by
  rw [← Shear.map_true l₀.on]; exact stays_map l₀ _

theorem stays_one : Stays C (1 : Matrix V V K) := by
  refine ⟨?_,by simp⟩
  intro i j e
  have : i = j := by by_contra g; exact e (Matrix.one_apply_ne g)
  rw [this]

theorem stays_action (l₀ : Shear.ListOK C ρ) : Stays C (Ridge.action true ρ) := by
  induction ρ with
  | nil => simpa [Ridge.action] using stays_one (C:=C) (K:=K)
  | cons o ρ ih =>
    rw [action_cons]
    exact (ih fun e v => l₀ _ (.tail _ v)).mul (stays_inv (l₀ _ (.head _)))

theorem stays_pile (p₀ : Pile M a D C E x o' ρ t) (s : o'.scope ⊆ G) :
    Stays G (Ridge.action true (o'::ρ)) := by
  apply stays_action
  intro e k
  have z := (p₀.high x.q 0 (by simp)).ok _ k
  exact {z with scope := (p₀.contains _ (List.mem_map_of_mem k)).trans s}


end
end FastLDMI.Crest
