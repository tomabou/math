import FastLDMI.Global.Clay.Allocate

/-! # The semantic state appended when installing one branch -/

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

def pad (C : Finset V) (ind : V → U) (J : Matrix U U K) : Matrix V V K :=
  Matrix.of fun i j => if j ∈ C then J (ind i) (ind j) else 0

theorem pad_eq (sc : Span (inside C) e) (u : Function.LeftInverse ind e) (J : Matrix U U K) :
    (pad C ind J).submatrix e e = J := by
  ext i j
  simp [pad,show e j ∈ C from sc.mem j,u _]

def joint (C : Finset V) (e : U → V) (ind : V → U) (k p : U) (X : Info V K)
    (x : Bed V K) (φ : V → K) (l : ℤ) (u : Record U K) (w : U → ℤ) :
    Info V K where
  price i := grow w k l (ind i)
  height i := if ind i = k then 0 else u.height (ind i)
  output i := if ind i = k then ∅ else
    C.filter fun j => ∃ v ∈ u.pick (ind i), j ∈ X.output (e v)
  physical := pad C ind (X.jump x e k p φ l u w * X.physical.submatrix e e)
  transform := pad C ind (X.jump x e k p φ l u w * X.transform.submatrix e e * (fan k (φ ∘ e))ᵀ)
  grade := pad C ind (extendRows k (X.grade.submatrix e e) u)

theorem grow_fork (sc : Span (inside C) e) (r : Function.LeftInverse ind e)
    (f : Badge.Frame X x e s) (w : X.probe x e k φ p ≠ 0)
    (z : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u op γ)
    (l : ℤ) :
    Badge.Fork (inside C) X (joint C e ind k p X x φ l u op.price) e k p x φ l s u op.price := by
  refine ⟨sc,f,w,z.toExact,⟨z.covers_all,?_,pad_eq sc r _,?_⟩,?_,?_,pad_eq sc r _,pad_eq sc r _⟩
  · intro i; simp [joint,r i]
  · intro i j
    by_cases t : i=k
    · simp [joint,r i,t,r _]
    simp [joint,r i,show e j ∈ C from sc.mem j,t]
  · intro i _ j n
    change j ∉ C at n
    simp [joint,pad,n]; split <;> simp [n]
  exact funext fun i => congrArg (grow op.price k l) (r i)

end
end FastLDMI.Global.Clay
