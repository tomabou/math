import FastLDMI.Global.Clay.Sheet

/-! # Reading a packet and selecting its new coordinates -/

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
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}


structure Trial (U K : Type) where
  slots : Slots U
  rates : U → ℤ
  probe : U → K
  device : Heavy.Machine U K

def consult (a : Axis U) (v : Axis V) (w : Sheet V U W K) (solver : Heavy.Solver U K)
    (Z : V → Spoke.Cell V K) (D : List (W → K)) := do
  let t ← makeSlots a w.e w.x.m w.ind Z
  let r ← access a w.e w.x.m Z Spoke.Cell.price
  let h ← Pulse.read w.e w.k
  let α ← Pulse.read w.x.q h
  let B ← gather a t r w.live w.side D
  let e ← column v a w.e w.φ w.sons Z r α
  let g ← Pulse.fst e
  let f ← Pulse.snd e
  let y ← solver a w.k t B f w.b r α
  let _ ← ref r
  let _ ← ref t
  let _ ← ref g
  ref (Trial.mk t r g y)

structure Sound (γ : ℕ) (w : Sheet V U W K) (X : Info V K) (s : Slots U)
    (op : Heavy.Machine U K) (u : Record U K) (p : U) (src : (U → K) → ℕ → K) : Prop where
  frame : Badge.Frame X w.x w.e s
  problem : Heavy.Problem s (X.contact w.x w.e) (X.probe w.x w.e w.k w.φ)
    w.b (X.price ∘ w.e) (w.x.q (w.e w.k))
  valid : Heavy.Issued w.k s (X.contact w.x w.e) (X.probe w.x w.e w.k w.φ)
    w.b (X.price ∘ w.e) (w.x.q (w.e w.k)) u op γ
  flows : Heavy.Flow w.k s (X.contact w.x w.e) (X.probe w.x w.e w.k w.φ)
    w.b (X.price ∘ w.e) (w.x.q (w.e w.k)) u op
  core : Heavy.Core w.k p s (X.probe w.x w.e w.k w.φ) w.b u op src γ

def trial (w : Sheet V U W K) (X : Info V K) (s : Slots U) (op : Heavy.Machine U K) :=
  Trial.mk s (X.price ∘ w.e) (X.transform.submatrix w.e w.e *ᵥ (w.φ ∘ w.e)) op

def Legit (γ : ℕ) (w : Sheet V U W K) (X : Info V K) (y : Trial U K) :=
  ∃ s op u p src, Sound γ w X s op u p src ∧ y = trial w X s op

def base (v n m γ H : ℕ) :=
  80+v*16+(100+fee γ H)*n + 121*(n+1)*(m+1)+γ*n*(m+1)

variable (v₀ : Good γ C h ι w₀) (a₀ : Branch P (inside C) h q M w₀.len w₀.φ w₀.x L)
    (r₀ : Badge.Ready P (inside C) w₀.x L X)
    (alt : Alt P.mat) (honest : Honest P) (ev : EvenLegal P)
    (d₀ : Spoke.Range γ H C w₀.x.m X Z)
    (vs : Visible C ι F' X)
    (sol : Heavy.Solves solver γ)
include v₀ a₀ r₀ alt honest ev d₀ vs sol

theorem consult_ok (a : Axis U) (v : Axis V) :
    (consult a v w₀ solver Z (packets P F' ι w₀.e w₀.side)).Ensures
      (Legit γ w₀ X) (base v.len C.card w₀.side.length γ H) := by
  unfold consult
  apply Ensures.mono
  · apply (slots_ok a₀.low v₀.span d₀ a v₀.inverse).then_do
    intro s z
    have A := price_ok a₀.low v₀.span d₀ a
    apply Pulse.fixed A.1 A.2
    apply Pulse.fixed (show (Pulse.read w₀.e w₀.k).val = w₀.e w₀.k from rfl) (le_refl 3)
    apply Pulse.fixed (show (Pulse.read w₀.x.q (w₀.e w₀.k)).val = w₀.x.q (w₀.e w₀.k) from rfl)
      (le_refl 3)
    have B := gather_ok a₀.low v₀.span z r₀ vs alt a v₀.rim
    rw [v₀.card z,← v₀.live] at B
    apply Pulse.fixed B.1 B.2
    have t := column_ok a₀ v₀.span v₀.center v₀.list d₀ r₀ v a
    rw [← v₀.center] at t
    apply Pulse.fixed t.1 t.2
    apply Pulse.fixed rfl (le_refl 2)
    apply Pulse.fixed rfl (le_refl 2)
    have j := v₀.problem a₀ r₀ alt honest ev z
    have r := sol a w₀.k j
    rw [v₀.card z] at r
    apply r.then_do
    rintro op ⟨u,i,f⟩
    obtain ⟨p,src,c⟩ := i.compact
    exact ⟨⟨s,op,u,p,src,⟨z,j,i,f,c⟩,rfl⟩,le_refl 7⟩
  rw [v₀.length a,Spoke.card v₀.span,base]
  ring_nf;omega

end
end FastLDMI.Global.Clay
