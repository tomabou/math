import FastLDMI.Current.Heavy

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Sift
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {ξ ξ' : State V W K} {p₀ : Piece V K}


def full (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ)
    (C : Finset V) (x : Store V K) (g : Grove.Code.Result V K) (ξ : State V W K) := do
  let q ← ref x.q
  let Z ← finish T v w E M a m q ξ
  let Y ← light v w C g Z
  Pulse.join Y ([] : List (Event V K))

set_option maxHeartbeats 130000 in
theorem full_ok (F : Layout T K v w E M a m β R)
    (H : Hold M a D C E x ξ.2 u) (r : ξ.2.length ≤ R*M) (b : Fences C g)
    (d : 3*a ≤ 4*C.card) (z₀ : M^2 + M^2 * C.card ≤ z) :
    Advances M a m β R D C E g.store ξ u (Crest.mask C (motion g))
      (7*price β R*z) (full T v w E M a m C x g ξ) := by
  have c := overhead F (G:=C) (t:=0) (by rwa [add_zero] : M^2 + M^2 * C.card + 0 ≤ z)
  have k := direct F d z₀
  have b₀ := finish_ok F H r
  let p := finish T v w E M a m x.q ξ
  have e : (full T v w E M a m C x g ξ).val =
      ((light v w C g p.val).val,[]) := rfl
  have t : (full T v w E M a m C x g ξ).time =
      2+(p.time+1+((light v w C g p.val).time+1+4)) := rfl
  have a₀ : p.valᵀ = value ξ := b₀.1
  have a₁ : p.time ≤ 10 + price β R * quota M a m u ξ.2 := b₀.2
  constructor
  · rw [e,value_nil,light_val _ _ b,a₀]
  · rw [e]; exact Nat.zero_le _
  refine ⟨0,by rw [e];exact .empty,?_⟩
  rw [e,t]
  simp only [Prod.snd]
  rw [quota]
  linarith only [c,k,a₁,light_le v w C g p.val,Nat.zero_le v.len]


end
end FastLDMI.Current
