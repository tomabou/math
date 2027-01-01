import FastLDMI.Rise.Compare
import FastLDMI.Arbor.Extend

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Rise
open Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h i j k : V}
  {P R : Rep V K} {A : Matrix V V K} {x y : H V → K} {f r : V → K} {q : V → ℤ}
  {J : Finset V} {T S : Table V K} {b : ℤ}

open Arbor
variable {W : Type} [Fintype W] [DecidableEq W]
  {F G : Input V K} {C : V → Prop} {e : W → V} {L M N : Matrix V V K}
  {B : Bed V K} {U D : Store V K} {s t : V → ℤ}

variable {l : ℤ} {z : W} {g : V → K} {p : V → ℤ}

variable {a : V → Twig V K}

def crown (h : V) (q : V → ℤ) (l : ℤ) (g : V → K) (D : Store V K) : Store V K :=
  ⟨⟨fun _ => h,q,0⟩,fun _ => .fork l g D.toBed D.nodes⟩

theorem crown_forest (d : Branch F C h q L l g D.toBed M) (u : Forest F C D M) :
    Forest F C (crown h q l g D) L := by
  have f : region C (fun _ : V => h) h = C := by ext; simp [region]
  refine ⟨⟨fun _ _ => rfl,?_,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ n => (n rfl).elim,?_⟩,?_⟩
  · intro i _
    simp only [crown,f]
    exact d.face
  · intro U _ _ e s
    ext i j
    simp [crown,exterior]
  intro i _
  simp only [crown,f]
  exact .fork d u.stored

open Stability

theorem crown_joint (d : Branch F C h q L l g D.toBed M) (i j : V) :
    joint (crown h q l g D) i j = joint D i j + l := by
  simp only [joint,crown,Stability.depth,max_eq_right d.positive.le,↓reduceIte,add_comm]

def partialPrice (h : V) (q : V → ℤ) (l : ℤ) : V → ℤ :=
  fun i => if i = h then q i + l else q i - l

theorem shorten (d : Branch F C h q L l g B M) (u : 0 < b) :
    Branch F C h (partialPrice h B.q b) L b g B M := by
  have y : Shift C h q (partialPrice h B.q b) (b-l) := by
    intro i r
    rw [partialPrice,d.prices _ r]; split <;> omega
  simpa only [add_sub_cancel] using d.length y (by omega)

structure Repaired (e : W → V) (C : V → Prop) (F G : Input V K)
    (D U : Store V K) (L M : Matrix V V K) : Prop where
  old : Forest F C D L
  new : Forest G C U M
  above : Bounds e D.q U.q L M 0 (increase F G e)

namespace Repaired
variable (proof : Repaired e C F G D U L M)
include proof

theorem depth (a : Raise F G C) (v : Span C e) (u : C i) (z : C j)
    (n : i ≠ j) (p : F.mate i ≠ j) :
    |joint D i j - joint U i j| ≤ increase F G e :=
  stability proof.old proof.new a.alt a.back a.mat a.same v (a.nonneg v)
    (proof.above.near (a.nonneg v) (proof.old.unit v) (proof.new.unit v)) u z n p

end Repaired


end
end FastLDMI.Rise
