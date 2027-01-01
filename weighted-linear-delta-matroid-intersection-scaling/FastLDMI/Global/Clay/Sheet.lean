import FastLDMI.Global.Clay.Growth

/-! # A branch packet and its list of available registers -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}

/-- Every array mentioned here is already part of the request.
The packet separately contains current side columns. -/
structure Sheet (V U W K : Type) where
  e : U → V
  ind : V → U
  k : U
  b : U
  x : Bed V K
  φ : V → K
  len : ℤ
  sons : List V
  side : List U
  pool : List W
  live : U → W
  back : W → U

structure Good (γ : ℕ) (C : Finset V) (h : V) (ι : V → W) (w : Sheet V U W K) : Prop where
  span : Span (inside C) w.e
  inverse : Function.LeftInverse w.ind w.e
  center : w.e w.k = h
  best : Top C w.x.m (w.e w.b)
  list : Types w.sons C w.x.m
  rim : Rim w.side w.e w.x.m (w.e w.b)
  live : w.live = ι ∘ w.e
  back : Function.LeftInverse w.back w.live
  pool : Pool ι w.pool (γ*(w.side.length+1))

variable {w₀ : Sheet V U W K}
    (v₀ : Good γ C h ι w₀) (a₀ : Branch P (inside C) h q M w₀.len w₀.φ w₀.x L)
    (r₀ : Badge.Ready P (inside C) w₀.x L X)
    (alt : Alt P.mat) (honest : Honest P) (ev : EvenLegal P)
include v₀

theorem Good.length (a : Axis U) : a.len = C.card := Spoke.length _ v₀.span

theorem Good.partition (fr : Badge.Frame X w₀.x w₀.e s) :
    w₀.side.length + (part C w₀.x.m (w₀.e w₀.b)).card = C.card := by
  have y := v₀.rim.length fr v₀.span
  have p := Spoke.side (b:=w₀.b) v₀.span fr
  omega

theorem Good.card (fr : Badge.Frame X w₀.x w₀.e s) :
    Heavy.side s w₀.b = w₀.side.length + 1 := (v₀.rim.length fr v₀.span).symm

include a₀ r₀ alt honest ev

theorem Good.problem (fr : Badge.Frame X w₀.x w₀.e s) :
    Heavy.Problem s (X.contact w₀.x w₀.e) (X.probe w₀.x w₀.e w₀.k w₀.φ)
      w₀.b (X.price ∘ w₀.e) (w₀.x.q (w₀.e w₀.k)) := by
  obtain ⟨b,y⟩ := a₀.low.heads v₀.span
  have a := r₀.frame a₀.low v₀.span y
  have t : s = (r₀.family a₀.low v₀.span y).slots := by
    have m := funext fun i => v₀.span.inj ((fr.hub i).trans (a.hub i).symm)
    cases s
    cases g : (r₀.family a₀.low v₀.span y).slots
    rw [g] at m a
    exact congr (congr (congrArg Slots.mk m) (fr.usable.trans a.usable.symm))
      (fr.height.trans a.height.symm)
  rw [t,v₀.center]
  exact r₀.problem a₀ v₀.span y v₀.center alt honest ev (mem_sons.mp v₀.best.1).2


end
end FastLDMI.Global.Clay
