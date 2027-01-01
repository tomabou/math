import FastLDMI.Arms.TJ.Seed.Fresh

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

structure Block (V K : Type) where
  zone : Finset V
  o : Extended.Reply V K

def Block.entry (b : Block V K) : TF.Entry V K := ⟨b.o.pivot,b.o.api⟩
def flat (L : List (Block V K)) := L.map Block.entry

structure Part (h : V → V) (B : Matrix V V K) (s D : Finset V)
    (m : V → V) (c : ℕ) (W : Site V K) (G : TF.Book V K b)
    (o : Extended.Reply V K) : Prop where
  rule : G.Rule h B W
  good : TF.Good o.api (project (erased D m W.zone) G) c
  hidden : Hidden (erased D m W.zone) G o.omitColumn
  pivot : o.pivot = W.pivot
  zero : blank (erased D m W.zone) W.normal
  forced : ∀ i ∈ W.zone, i ∈ D → W.normal i ≠ 0 → W.pivot = i
  isolated : ∀ i, exposed D m W i → ∃ p, o.label i = some p.val ∧
      G.arm p = Star.unitVec K i ∧ ∀ q, q ≠ p → G.arm q i = 0
  uniform : ∀ price, Colors B s price → ∀ p, Mono W.zone price (G.arm p)
  unique : TF.Unique o.api

theorem part [DecidableEq K] (e : W.zone ⊆ s)
    (v : Seed.Child h B s D m W) (w : Coat.Ready d h B W D m o c) :
    ∃ b, ∃ G : TF.Book V K b, Part h B s D m c (turns (Coat.pivot d D) W) G o := by
  obtain ⟨b,G,r,g⟩ := w.rule
  obtain ⟨t,f,-⟩ := Coat.pivot_ok v.input d
  refine ⟨_,_,t.rule r.full,g,r.hidden,w.choose,?_,?_,?_,?_,w.unique⟩
  · intro i z
    change _ * W.normal i = 0
    exact mul_eq_zero_of_right _ (v.input.zero _ z)
  · intro i y k m
    exact f _ y k (fun u => m (mul_eq_zero_of_right _ u))
  · rintro i ⟨a,b,c,y⟩
    exact r.isolated i ⟨a,b,c,(mul_eq_zero.mp y).resolve_left (inv_ne_zero t.nz)⟩
  intro q a
  exact r.homogeneous q (fun i l j r => a i (e l) j (e r)) (v.normal _ a)

inductive Prepared (h : V → V) (B : Matrix V V K) (s D : Finset V) (m : V → V) (c : ℕ) :
    List (Block V K) → List (Site V K) → Prop
  | nil : Prepared h B s D m c [] []
  | cons {A o b} {G : TF.Book V K b} {N Q} :
      Part h B s D m c A G o → Prepared h B s D m c N Q →
      Prepared h B s D m c (⟨A.zone,o⟩::N) (A::Q)

end Loom

end
end FastLDMI.Arms.TJ
