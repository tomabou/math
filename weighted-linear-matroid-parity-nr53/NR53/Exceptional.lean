import NR53.Perturb
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! Finite exceptional sets for a one-parameter algebraic family.
An infinite field is used only to prove the structure theorem. -/
set_option autoImplicit false
namespace NR53.Skew
open Matrix Filter Polynomial Finset
variable {F I U : Type} [Field F] [Fintype I] {f g : F → F}

def Poly (f : F → F) := ∃ p : Polynomial F, ∀ x, p.eval x = f x

namespace Poly
theorem const (b : F) : Poly (fun _ : F => b) :=
  ⟨C b,by simp⟩
theorem var : Poly (fun a : F => a) := ⟨X,by simp⟩

theorem add (a : Poly f) (b : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,t⟩ := b
  exact ⟨p+q,by simp [h,t]⟩

theorem mul (a : Poly f) (b : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,t⟩ := b
  exact ⟨p*q,by simp [h,t]⟩

theorem affine (b c : F) : Poly (fun x => b+x*c) :=
  (const b).add (var.mul (const c))

theorem sum {b : U → F → F} (h : ∀ i, Poly (b i)) (s : Finset U) :
    Poly (fun x => ∑ i ∈ s, b i x) := by
  unfold Poly at h
  choose p q using h
  exact ⟨∑ i ∈ s, p i,by intro x; simp only [eval_finsetSum,q]⟩

theorem dot {u v : F → I → F} (a : ∀ i, Poly (fun x => u x i))
    (b : ∀ i, Poly (fun x => v x i)) : Poly (fun x => u x ⬝ᵥ v x) :=
  sum (b := fun i x => u x i*v x i) (fun i => (a i).mul (b i)) univ

theorem act {A : F → Matrix I I F} {u : F → I → F}
    (a : ∀ i j, Poly (fun x => A x i j)) (b : ∀ i, Poly (fun x => u x i))
    (i) : Poly (fun x => (A x *ᵥ u x) i) :=
  dot (u := fun x => A x i) (a i) b

theorem nz (a : Poly f) {t : F} (ok : f t ≠ 0) : ∀ᶠ x in cofinite, f x ≠ 0 := by
  obtain ⟨p,h⟩ := a
  have e : p ≠ 0 := by rintro rfl; simp [← h] at ok
  rw [Filter.Eventually,mem_cofinite]
  exact (finite_setOfPred_isRoot e).subset (by
    intro x h0; simpa [IsRoot,h] using h0)

theorem ident [Infinite F] (a : Poly f) (e : ∀ᶠ x in cofinite, f x = 0) (t : F) :
    f t = 0 := by
  by_contra b
  obtain ⟨x,h,j⟩ := (e.and (a.nz b)).exists
  exact j h

end Poly

theorem ev_slope [Infinite F] {a b : F}
    (e : ∀ᶠ x : F in cofinite, a+x*b = 0) : b = 0 := by
  have g := (Poly.affine a b).ident e
  have z := g 0; have y := g 1
  simp at z
  simpa [z] using y

theorem ev_quadratic [Infinite F] {a b c : F}
    (e : ∀ᶠ x : F in cofinite, a+x*(b+x*c) = 0) : b = 0 := by
  have q : Poly (fun x => a+x*(b+x*c)) :=
    (Poly.const a).add (Poly.var.mul (Poly.affine b c))
  have z := q.ident e 0
  simp at z
  have r : ∀ᶠ x : F in cofinite, b+x*c = 0 := by
    refine (e.and (eventually_cofinite_ne (0:F))).mono ?_
    rintro x ⟨h,l⟩
    rw [z,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left l
  simpa using (Poly.affine b c).ident r 0

theorem almost_regular [DecidableEq I] {B L J : Matrix I I F}
    (g : Good B L) (h : Simple J) (b : F) :
    ∀ᶠ a in cofinite, Good B (L + (a/(1+a*b)) • J) := by
  obtain ⟨r,q⟩ := h.loop g.altP
  have e := (Poly.affine 1 (b-r)).nz (t := 0) (by simp)
  have u := (Poly.affine 1 b).nz (t := 0) (by simp)
  refine (e.and u).mono ?_
  rintro a ⟨z,l⟩
  have m : a/(1+a*b)*(1+a/(1+a*(b-r))*r) = a/(1+a*(b-r)) := by
    field_simp
    ring
  exact (g.shift h.alt q m).1

end NR53.Skew
