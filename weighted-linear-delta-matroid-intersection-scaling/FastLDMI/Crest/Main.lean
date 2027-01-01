import FastLDMI.Crest.Range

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


def Praised (G : Finset V) : Option (Event V K) → Prop
  | none => True
  | some e => Shear.Legal G e

theorem praised (z₀ : Forest P (inside C) x L) (r : Impact C x y o ζ) :
    Praised o.scope ζ := by
  cases r with
  | fresh => trivial
  | extend e c t _ _ => rw [← t]; exact legal c z₀

theorem praised_stays (u : Praised G ζ) : Stays G (prior ζ) := by
  cases ζ with
  | none => exact stays_one
  | some e => exact stays_act u

theorem split_mask (s : G ⊆ C) (u : Borderless (inside (C \ G)) A)
    (v : Stays G B) (e : ∀ i ∈ G, ∀ j, A j i = B j i) :
    mask C A = mask (C \ G) A * B := by
  ext j i
  by_cases k : i ∈ G
  · rw [on_left (stays_mask u) v.1 (disjoint_left.mpr (fun _ b v => (mem_sdiff.mp v).2 b)) k]
    simp [mask,s k,e _ k j]
  rw [on_right v k]
  simp [mask,k]

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

theorem factor (s : 2 ≤ M) (y₀ : Forest P (inside C) out N) :
    mask C (total C P.mate x d) =
    mask (C \ wing) (total C P.mate x d) * prior (priorEvent C h x d) *
      (Veil.act root₀)⁻¹ := by
  obtain ⟨c,e,_,r⟩ := affect z₀ w₀ k₀ s
  rw [Matrix.mul_assoc]
  refine split_mask (smaller ..) (other z₀ w₀ (h:=h)).all ?_ ?_
  · have z := (praised_stays (praised z₀.trim r)).mul (stays_inv (legal c y₀))
    rw [e] at z; exact z
  intro i g j
  simpa only [Matrix.one_mul] using match_col z₀ w₀ k₀ s g y₀ (1 : Matrix V V K) j


end
end FastLDMI.Crest
