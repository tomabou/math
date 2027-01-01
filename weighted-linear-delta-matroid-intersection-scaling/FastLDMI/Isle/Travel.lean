import FastLDMI.Isle.Scene
import FastLDMI.Rise.Path

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

open Rise
variable {r t : V → ℤ} {g w : V → K} {u : ℤ} {A : Matrix V V K}

/-- The applied basis, its speed and the transported source in any
enumeration of the local component. -/
structure Travel (C : Finset V) (q r : V → ℤ) (L M : Matrix V V K)
    (f g : V → K) (u : ℤ) : Prop where
  speed : ∀ {W : Type} [Fintype W] [DecidableEq W] {e : W → V},
    Span (inside C) e → Bounds e q r L M u u
  read : ∀ {W : Type} [Fintype W] [DecidableEq W] {e : W → V},
    Span (inside C) e → g ∘ e = Source e f L M

namespace Travel
theorem compose (a : Travel C q r L M f g l) (b : Travel C r t M N g w u)
    (v : Borderless (inside C) M) (m : IsUnit M.det) :
    Travel C q t L N f w (l+u) := by
  constructor
  · intro W _ _ e s; exact (a.speed s).compose (b.speed s) (v.unit s m)
  intro W _ _ e s
  rw [b.read s,Source,a.read s,Source,vecMul_vecMul,bridge_comp (v.unit s m)]; rfl

theorem restrict (s : Span (inside C) e) (a : Borderless (inside C) A) (f : V → K) :
    (f ᵥ* A) ∘ e = (f ∘ e) ᵥ* (A.submatrix e e) := by
  funext i; symm
  exact s.sum (fun j => f j * A j (e i)) fun j n =>
    mul_eq_zero_of_right _ (by by_contra h; exact n ((a h).mpr (s.mem i)))

theorem via (a : Borderless (inside C) A) (b : IsUnit A.det)
    (v : Borderless (inside C) L) (m : IsUnit L.det)
    (down : Respects q (fun i => r i + l) A⁻¹)
    (up : Respects r (fun i => q i + l) A) (f : V → K) :
    Travel C q r L (A * L) f (f ᵥ* A⁻¹) l := by
  have h {W : Type} [Fintype W] [DecidableEq W] {e : W → V} (s : Span (inside C) e) :
      bridge L (A*L) e = A.submatrix e e := by
    rw [bridge,a.left s,Matrix.mul_assoc,mul_nonsing_inv _ (v.unit s m),Matrix.mul_one]
  have k {W : Type} [Fintype W] [DecidableEq W] {e : W → V} (s : Span (inside C) e) :
      bridge (A*L) L e = A⁻¹.submatrix e e := by
    rw [← bridge_inv (v.unit s m),h s,a.sub_inv s b]
  constructor
  · intro W _ _ e s
    constructor
    · rw [k s]; exact fun _ _ z => down z
    · rw [h s]; exact fun _ _ z => up z
  intro W _ _ e s
  rw [Source,k s,restrict s a.inv]

theorem shear (a : d.Coherent) (b : ∀ i j, d.group i = d.group j → (i ∈ C ↔ j ∈ C))
    (v : Borderless (inside C) L) (m : IsUnit L.det)
    (down : Respects q (fun i => r i + l) d.back)
    (up : Respects r (fun i => q i + l) d.forward) (f : V → K) :
    Travel C q r L (d.forward * L) f (f ᵥ* d.back) l := by
  have e : Borderless (inside C) d.forward := fun _ _ z => b _ _ (a.localForward z)
  simpa only [a.inv] using via e a.unit v m (by rw [a.inv]; exact down) up f
end Travel

theorem Beam.move (z : Beam C q p f) (a : Borderless (inside C) A)
    (h : Respects q r A) : Beam C r p (f ᵥ* A) := by
  constructor
  · intro i n
    apply sum_eq_zero; intro j _
    by_cases m : A j i = 0
    · exact mul_eq_zero_of_right _ m
    rw [z.localize j (mt (a m).mp n),zero_mul]
  intro i n
  by_contra t
  apply n
  apply sum_eq_zero; intro j _
  by_cases m : A j i = 0
  · exact mul_eq_zero_of_right _ m
  have e : f j = 0 := by by_contra g; exact t ((z.source _ g).trans (h m))
  rw [e,zero_mul]


end
end FastLDMI.Isle
