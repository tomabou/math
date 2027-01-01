import FastLDMI.Fold.Recover
import FastLDMI.Replay.Run
import FastLDMI.Response.Feed

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fold
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Scant Peel Thaw
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable {E : Fin k → Event V K} {N : ℕ → Matrix V V K} {X : Matrix V V K}
open Replay
variable {Q : Input V K} {a₀ : Action V K} {Y Z₀ : Stripe V K}
  {a₁ : Fin k → Action V K} {w₁ : Unroll.Path P D s}

def stub (o : Event V K) (g : Action V K) (q : V → ℤ) : Event V K :=
  ⟨o.scope,g.hub,g.row,o.len,⟨id,q,0⟩⟩

def labels (s : Fin k → Event V K) (g : Fin k → Action V K) (q : ℕ → V → ℤ) :=
  fun a => stub (s a) (g a) (q a)

structure Schedule (w : Unroll.Path P D s) (Q : Input V K) (g : Fin k → Action V K)
    (q : ℕ → V → ℤ) (N : ℕ → Matrix V V K) : Prop where
  sw : Switch P Q D
  start : N 0 = Response.first w
  base : q 0 = (Response.began w Q).q
  price : ∀ i : Fin k, q (i.val+1) = pay (s i) (g i) (q i)
  change : ∀ i : Fin k, N (i.val+1) = fan (g i).hub (g i).row * N i
  action : ∀ i : Fin k, Clip.Correct P D (s i) (g i) (w.L (i.val+1)) (N i) (q i)
  tight : Short (labels s g q)

variable {π : ℕ → V → ℤ}

namespace Schedule
variable (h : Schedule w₁ Q a₁ π N)
include h

theorem on (a : Fin k) : (a₁ a).row (a₁ a).hub = 1 := by
  let C := fun i => i ∈ (s a).scope
  let j : Subtype C := ⟨_,(h.action a).hub⟩
  let i : Subtype C := ⟨_,(w₁.step a).hub⟩
  obtain ⟨_,_,_,_,p,d⟩ := (h.action a).read (Span.subtype C) i j rfl rfl
  exact (congrFun d j).trans (p.ready.trim _).unit

theorem track : Track s (labels s a₁ π) N :=
  ⟨fun _ => rfl,fun a => ⟨Subset.rfl,(h.action a).hub,h.on a,(h.action a).row⟩,h.change⟩

theorem contact (i : Fin k) : Seen Q (w₁.x i) (N i) (trace (labels s a₁ π) N (-Q.mat) 0)
    (fun j => j ∈ (s i).scope) :=
  fun _ _ a b => h.track.read (alt_neg h.sw.new) w₁ i a b

theorem final : Seen Q (w₁.x k) (N k) (trace (labels s a₁ π) N (-Q.mat) 0) All :=
  fun _ _ _ _ => h.track.last (alt_neg h.sw.new) w₁

end Schedule

end
end FastLDMI.Fold
