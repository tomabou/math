import FastLDMI.Arbor.Congr

/-!
# Changing the length or the accumulated row of an existing branch
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V U K : Type} [Field K] [DecidableEq V]
  {P : Input V K} {C : V → Prop} {h : V}
  {L M N : Matrix V V K} {q r : V → ℤ} {e : U → V} {k : U}
  {l z : ℤ} {f g : V → K} {x : Bed V K}

/-- This effect can be computed by a sparse row operation. -/
def Retouch (C : V → Prop) (h : V) (g : V → K) (N L : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → N.submatrix e e = fan k (g ∘ e) * L.submatrix e e

def Shift (C : V → Prop) (h : V) (q r : V → ℤ) (z : ℤ) :=
  ∀ i, C i → r i = if i = h then q i + z else q i - z

theorem Shift.add {v : V → ℤ} (a : Shift C h q r l) (b : Shift C h r v z) :
    Shift C h q v (l+z) := by
  intro i u; rw [b _ u,a _ u]; split <;> omega

theorem Shift.view [DecidableEq U] (a : Shift C h q r l) (s : Span C e) (b : e k = h) :
    r ∘ e = grow (q ∘ e) k l := by
  ext i
  rw [Function.comp_apply,a _ (s.mem _),grow,Function.comp_apply,← b]
  simp only [s.inj.eq_iff]

theorem Retouch.refl : Retouch C h (Star.unitVec K h) L L := by
  intro U _ _ e s k b
  suffices y : fan k (Star.unitVec K h ∘ e) = 1 by rw [y,Matrix.one_mul]
  ext i j
  by_cases d : i = k
  · subst i
    rw [fan,updateRow_self]
    simp only [Function.comp_apply,Star.delta,← b,s.inj.eq_iff,one_apply]
  rw [fan,updateRow_ne d]

theorem combine_view [DecidableEq U] (s : Span C e) (b : e k = h) (f g : V → K) :
    combine h f g ∘ e = combine k (f ∘ e) (g ∘ e) := by
  ext i
  simp only [Polar.combine,Function.comp_apply,Pi.add_apply,Pi.sub_apply,Star.delta,← b,s.inj.eq_iff]

namespace Branch
variable (y : Branch P C h q L l f x M)
include y

theorem retouch (v : Retouch C h g N L) (p : g h = 1)
    (d : ∀ i, C i → g i ≠ 0 → q h ≤ q i) (r' : Shift C h q r z) (u : 0 < l+z) :
    Branch P C h r N (l+z) (combine h f g) x M := by
  have a : Shift C h x.q r (l+z) := Shift.add y.prices r'
  have topRow {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {k : U}
      (s : Span C e) (b : e k = h) : Ready (grow (x.q ∘ e) k l) k (g ∘ e) := by
    rw [← y.price s b]
    exact ⟨by rw [Function.comp_apply,b,p],fun j n => by
      rw [Function.comp_apply,b]; exact d _ (s.mem j) n⟩
  have step {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {k : U}
      (s : Span C e) (b : e k = h) :
      (P.tile e x.q N).Ordinary ∧ (P.tile e r N).Good k := by
    have t := (y.good s b).refresh (y.base s) y.positive (topRow s b) u
    rw [P.update e x.q L (v s k b),P.rise e x.q N k _ (a.view s b)] at t
    exact t
  refine ⟨y.low,u,y.center,y.split,y.ordinary,y.parity,⟨by simp [combine,p,y.ready.1],?_⟩,a,?_,?_,?_⟩
  · intro i m n
    by_cases t : h = i
    · rw [t]
    by_cases w : f i = 0
    · have j : g i ≠ 0 := fun r => n (by simp [combine,w,r,t])
      have k := d _ m j
      rw [y.prices _ y.center,y.prices _ m,if_pos rfl,if_neg (Ne.symm t)] at k
      have := y.positive; omega
    exact y.ready.2 _ m w
  · intro U _ _ e s k b
    rw [v s k b,y.map s k b,← Matrix.mul_assoc,fan_compose (topRow s b).unit,
      combine_view s b]
  · intro U _ _ e s
    obtain ⟨k,b⟩ := s.fill h y.center
    exact (step s b).1
  intro U _ _ e s k b
  exact (step s b).2

theorem length (r' : Shift C h q r z) (u : 0 < l+z) :
    Branch P C h r L (l+z) f x M := by
  have a := y.retouch Retouch.refl (by simp) (fun i _ v => by
    by_cases p : h = i
    · rw [p]
    exact (v (by simp [p])).elim) r' u
  simpa [combine] using a

end Branch
end
end FastLDMI.Arbor
