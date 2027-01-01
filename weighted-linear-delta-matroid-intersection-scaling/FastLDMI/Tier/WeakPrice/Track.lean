import FastLDMI.Tier.WeakPrice.Seats

/-! # Concatenating upper-forest sections as priced linear actions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}


def cast (A X : Matrix V V K) (L : Polar.Change V K) := Polar.basis A * (slide X * L)

structure Track (σ : V → V) (g : V → V) (q : V → ℤ) (k : V → V) (p : V → ℤ)
    (A X : Matrix V V K) : Prop where
  first : Clean σ g
  last : Clean σ k
  merge : Merges g k
  unit : IsUnit A.det
  fixed : Stationary σ A
  aligned : Aligned k A
  send : ∀ {L J w r} (h : V),
    Live (seats σ g (g h)) L J (setPrice σ q r) w →
      ∃ s, (σ h = h → s = r) ∧ Live (seats σ k (k h)) (cast A X L) J (setPrice σ p s) w

theorem cast_mul (a : IsUnit A.det) (B X F : Matrix V V K) (L : Polar.Change V K) :
    cast B F (cast A X L) = cast (B*A) (Aᵀ * F * A + X) L := by
  rw [cast,cast,←Matrix.mul_assoc (slide F),slide_basis a]
  rw [Matrix.mul_assoc (Polar.basis A),←Matrix.mul_assoc (slide _),slide_mul,
      ←Matrix.mul_assoc,basis_mul,cast]

namespace Track

theorem refl (s : Clean σ g) (q : V → ℤ) :
    Track σ g q g q (1 : Matrix V V K) 0 := by
  refine ⟨s,s,fun _ _ h => h,by simp,fixed_one _,Aligned.one _,?_⟩
  intro L J w r h u
  rw [show cast 1 0 L = L by simp [cast]]
  exact ⟨r,fun _ => rfl,u⟩

theorem trans (v : Track σ g q g₁ q₁ A X) (u : Track σ g₁ q₁ g₂ q₂ B F) :
    Track σ g q g₂ q₂ (B*A) (Aᵀ*F*A + X) := by
  refine ⟨v.first,u.last,fun _ _ h => u.merge (v.merge h),
    by rw [det_mul]; exact u.unit.mul v.unit,fixed_mul u.fixed v.fixed,
    u.aligned.mul (v.aligned.coarser u.merge),?_⟩
  intro L J w r h y
  obtain ⟨s,j,z⟩ := v.send h y
  obtain ⟨t,d,a⟩ := u.send h z
  rw [cast_mul v.unit] at a
  exact ⟨t,fun e => (d e).trans (j e),a⟩

theorem join (s : Clean σ g) (s' : Clean σ k) (a : Merges g k) (b : Alt X)
    (d : Blank σ X) (u : Aligned k X) (f : Respects (-q) q X)
    (e : IsUnit A.det) (z : Aligned k A) (t : Stationary σ A) (w : Respects q q A) :
    Track σ g q k q A X := by
  refine ⟨s,s',a,e,t,z,?_⟩
  intro L J w₀ r h y
  obtain ⟨a₁,a₂⟩ := seat_link b d u f r (k h)
  exact ⟨r,fun _ => rfl, ((y.merge (seats_merge σ a h)).link b a₁ a₂).change
    e (seat_aligned z t _) (seat_filter w t _)⟩

end Track

end
end FastLDMI.Tier.WeakPrice
