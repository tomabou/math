import FastLDMI.Global.Clay.Study

/-! # Installing both orientations and both cached programs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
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


open Delivery

structure Gift (V W K : Type) where
  up : Stage W K
  down : Stage W K
  child : Spoke.Cell V K

def imprint (a : Axis U) (v : Axis V) (ω : Axis W) (w : Sheet V U W K) (Z : V → Spoke.Cell V K)
    (y : Trial U K) := do
  let h ← Pulse.read w.e w.k
  let α ← Pulse.read w.x.q h
  let s ← ref y.slots
  let r ← ref y.rates
  let g ← ref y.probe
  let m ← ref y.device
  let F ← allocate w.live w.back w.pool m
  let xy ← Press.install ω a F w.k s r α w.len m g
  let p ← Press.fast a w.k s r w.len m g
  let z ← Spoke.issue v a w.e w.ind w.k w.x.m w.φ w.len w.sons Z m p
  let x ← Pulse.fst xy
  let y ← Pulse.snd xy
  let _ ← ref z
  ref (Gift.mk x y z)

def emitted (w : Sheet V U W K) (X : Info V K) (s : Slots U)
    (op : Heavy.Machine U K) (u : Record U K) (p : U) (F : Press.Layout U W) :=
  Press.pair F w.k s (X.price ∘ w.e) (w.x.q (w.e w.k)) w.len op
    (Shadow.trim w.k op.price w.len (Heavy.baseRow w.k p u (X.probe w.x w.e w.k w.φ)
      (X.transform.submatrix w.e w.e *ᵥ (w.φ ∘ w.e))))

structure Installed (γ H : ℕ) (C : Finset V) (h : V) (w : Sheet V U W K)
    (X Y : Info V K) (s : Slots U) (op : Heavy.Machine U K) (u : Record U K) (p : U)
    (src : (U → K) → ℕ → K) (F : Press.Layout U W) (t : Gift V W K) : Prop
    extends Sound γ w X s op u p src where
  assigned : Granted w.live w.back w.pool op F
  run : (t.up,t.down) = emitted w X s op u p F
  ready : Fits γ H C h Y t.child
  fork : Badge.Fork (inside C) X Y w.e w.k p w.x w.φ w.len s u op.price

def Done (γ H : ℕ) (C : Finset V) (h : V) (w : Sheet V U W K)
    (X : Info V K) (t : Gift V W K) :=
  ∃ Y s op u p src F, Installed γ H C h w X Y s op u p src F t

def premium (v ω n m γ : ℕ) :=
  120+v*56+n*11+γ*(m+1)*17+(400*(ω+1)+200*(n+1))*(γ+1)*(m+1)

variable (v₀ : Good γ C h ι w₀) (a₀ : Branch P (inside C) h q M w₀.len w₀.φ w₀.x L)
    (r₀ : Badge.Ready P (inside C) w₀.x L X)
    (d₀ : Spoke.Range γ H C w₀.x.m X Z)
include v₀ a₀ r₀ d₀

theorem imprint_ok (a : Axis U) (v : Axis V) (ω : Axis W) (cap : C.card ≤ ω.len)
    {t : Trial U K} (c : Legit γ w₀ X t) :
    (imprint a v ω w₀ Z t).Ensures
      (Done γ (H+1) C h w₀ X) (premium v.len ω.len C.card w₀.side.length γ) := by
  obtain ⟨s,op,u,p,src,r,rfl⟩ := c
  have b := grow_fork v₀.span v₀.inverse r.frame r.core.nonzero r.valid w₀.len
  have y : op.special.length ≤ γ*(w₀.side.length+1) := by
    rw [← v₀.card r.frame]; exact r.core.width
  unfold imprint
  apply Ensures.mono
  · apply Pulse.fixed rfl (le_refl 3)
    apply Pulse.fixed rfl (le_refl 3)
    apply local_read;apply local_read;apply local_read;apply local_read
    apply (allocate_ok w₀.live w₀.back v₀.pool y v₀.back v₀.live).then_do
    intro F f
    let g := X.transform.submatrix w₀.e w₀.e *ᵥ (w₀.φ ∘ w₀.e)
    have j := Press.install_ok r.core ω a F (X.price ∘ w₀.e) (w₀.x.q (w₀.e w₀.k))
      w₀.len g (v₀.length a ▸ cap)
    rw [v₀.card r.frame] at j
    apply Pulse.fixed j.1 j.2
    have z := Press.fast_ok r.core r.valid a w₀.len g
    rw [v₀.card r.frame] at z
    apply z.then_do
    intro e f'
    apply (issue_ok a₀ v₀.center v₀.inverse r₀ v₀.list d₀ b r.valid v₀.best f' v).then_do
    intro cell ce
    exact ⟨⟨_,s,op,u,p,src,F,⟨r,f,rfl,ce,b⟩⟩,le_refl 9⟩
  rw [v₀.length a,premium]
  ring_nf;omega

end
end FastLDMI.Global.Clay
