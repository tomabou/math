import FastLDMI.Rise.Bounds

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

def Source (e : W → V) (g : V → K) (M N : Matrix V V K) :=
  (g ∘ e) ᵥ* (bridge N M e)

theorem read (v : Span C e) (y : e z = h) (d : Branch F C h q L l g B M) (N : Matrix V V K) :
    bridge N L e z = Source e g M N := by
  rw [bridge,d.map v z y,Matrix.mul_assoc]
  change ((fan z (g ∘ e) * bridge N M e) z) = _
  funext i
  simp only [Matrix.mul_apply,fan,updateRow_self,Source,vecMul,dotProduct]

theorem compare (a : Raise F G C) (v : Span C e)
    (d : Branch F C h q L l g B M) (u : Surface G C U.toBed N)
    (b : Bounds e B.q U.q M N l (increase F G e + l))
    (f : ∀ i, Source e g M N i ≠ 0 → B.q h + l ≤ U.q (e i)) :
    Bounds e q U.q L N 0 (increase F G e) := by
  obtain ⟨z,y⟩ := v.fill _ d.center
  have r := (basis_bounds v y d)
  have t : Bounds e B.q U.q L N l (increase F G e + l) := by
    simpa only [zero_add] using (Bounds.mk (e:=e) (q:=B.q) (s:=B.q)
      (L:=L) (M:=M) (l:=0) (b:=0) r.up r.down).compose b (d.low.unit v)
  have c : Respects (q ∘ e) (U.q ∘ e) (bridge N L e) := by
    intro i j n
    rw [Function.comp_apply,d.prices _ (v.mem i)]
    split
    next r =>
      have k := v.inj (r.trans y.symm)
      subst i
      rw [read v y d] at n
      rw [y]; exact f j n
    have m : B.q (e i) ≤ U.q (e j) + l := t.down n
    rw [Function.comp_apply]; omega
  have y' := a.transfer v (d.face.unit v) u c
  refine ⟨by simpa using c,?_⟩
  intro i j n
  by_cases k : j = z
  · subst j
    have r : U.q (e i) ≤ B.q (e z) + (increase F G e + l) := t.up n
    simp only [Function.comp_apply,d.prices _ (v.mem _),d.prices _ d.center,y,if_true] at r ⊢
    omega
  exact y'.away (d.top v z y) k n


end
end FastLDMI.Rise
