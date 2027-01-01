import FastLDMI.Global.Spoke.Shear

/-! # Composition of local actions around a stored child operator -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}

def Acts (e : U → V) (F : Matrix U U K) (n : ℕ) (p : Engine V K) :=
  ∀ y, (p y).Ensures (fun z => Patch e y z (F *ᵥ (y ∘ e))) n

def lift (a : Axis U) (e : U → V) (p : Engine U K) : Engine V K := fun y => do
  let z ← gather a e y
  let x ← p z
  scatter a e y x

def compose (p q : Engine V K) : Engine V K := fun y => do
  let z ← q y
  p z

variable {p q : Engine V K} {w : Engine U K} {F J : Matrix U U K} {n j : ℕ}

theorem writes (t : Span C e) (g : InZone C A) :
    Writes C A n p ↔ Acts e (A.submatrix e e) n p := by
  simp [Writes,Acts,Ensures,Paint.localize t g]

theorem localize (a : Axis U) (t : Function.Injective e) (v : Press.Computes n F w) :
    Acts e F (9+a.len*33+n) (lift a e w) := by
  intro y
  unfold lift
  apply Ensures.mono
  · apply Pulse.fixed (gather_ok a e y).1 (gather_ok a e y).2
    apply Pulse.fixed (v _).1 (v _).2
    exact scatter_ok a t _ _
  omega

theorem Acts.comp (u : Acts e F n p) (v : Acts e J j q) :
    Acts e (F*J) (j+1+n) (compose p q) := by
  intro y
  refine (v y).then_do fun z r => (u z).post ?_
  intro t g
  have a : z ∘ e = J *ᵥ (y ∘ e) := funext r.1
  refine ⟨?_,fun i h => (g.2 i h).trans (r.2 i h)⟩
  rw [← mulVec_mulVec,← a];exact g.1

def combine (a : Axis U) (e : U → V) (k : U) (f : U → K)
    (p : Engine U K) (q : Engine V K) : Engine V K :=
  compose (lift a e p) (compose q (lift a e (shear a k f)))

theorem combine_ok (a : Axis U) (k : U) (f : U → K) (t : Span C e)
    (z : InZone C A) (h : Writes C A j q) (u : Press.Computes n F w) :
    Acts e (F * A.submatrix e e * (fan k f)ᵀ) (24+a.len*95+n+j) (combine a e k f w q) := by
  rw [Matrix.mul_assoc]
  have b := (localize a t.inj u).comp (((writes t z).mp h).comp (localize a t.inj (shear_ok a k f)))
  convert b using 1
  ring

end
end FastLDMI.Global.Spoke
