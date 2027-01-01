import FastLDMI.Tier.WeakPrice.Merge

/-! # Reattaching all original roots and terminals at the unchanged physical origin -/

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

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


structure Original (ξ : Base V K) (x : Store V K) (L : Polar.Change V K) : Prop where
  cache : Cache ξ.P ξ.bank All x L
  roots : ξ.top.m = x.m
  prices : ξ.top.q = x.q
  seats : ∀ i, ξ.mate i = i → ξ.low.q i = x.q i
  internal : L = cast ξ.top.A ξ.cross ξ.L
  external : x.B = Table.inBasis ξ.top.A (remainder ξ.top.m ξ.full)

theorem Original.external_now (u : Original ξ x L)
    (v : Zone ξ m δ ξ.top.m w₀ M A) :
    Table.inBasis (A * ξ.top.A⁻¹) x.B = remainder ξ.top.m w₀.links := by
  have d := Track.unit ξ.path
  rw [u.external,inBasis_mul,←inBasis_mul ξ.top.A⁻¹,nonsing_inv_mul _ d,
    remainder, remainder, v.links,diagonal_change v.ordered]
  simp [Table.inBasis,Matrix.mul_sub,Matrix.sub_mul]

theorem Original.high (u : Original ξ x L) (v : Zone ξ m δ ξ.top.m w₀ M A)
    (s : ∀ i, ξ.mate i ≠ i → Dominates ξ.top w₀.output.q A i 0) :
    Respects x.q w₀.output.q (A * ξ.top.A⁻¹)⁻¹ := by
  rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (Track.unit ξ.path)]
  intro i j n
  by_cases h : ξ.mate j = j
  · have t := fixed_mul (Track.fixed ξ.path) (v.sweep.fixed.inverse v.sweep.unit)
    have a : i = j := by simpa only [t.col _ h,one_apply,ne_eq,ite_eq_right_iff,
      one_ne_zero,imp_false,not_not] using n
    rw [a,v.single _ h,u.seats _ h]
  rw [←u.prices]
  simpa using s _ h i n

theorem Original.repaired (u : Original ξ x L) (v : Zone ξ m δ ξ.top.m w₀ M A)
    (s : ∀ i, ξ.mate i ≠ i → Dominates ξ.top w₀.output.q A i 0) :
    Tiny.Repair m δ ξ.Q ξ.bank (Tiny.setB x 0) w₀.output L M (A * ξ.top.A⁻¹) := by
  have d := Track.unit ξ.path
  refine ⟨v.sweep.now,v.normal,v.clear,?_,?_,?_,?_,u.high v s,?_,?_⟩
  · intro i
    change x.m _ = x.m _
    rw [←u.roots,v.sweep.here.root]
  · change Aligned x.m _
    rw [← u.roots]
    exact v.sweep.here.contact
  · rw [det_mul]; exact v.sweep.unit.mul (isUnit_nonsing_inv_det _ d)
  · change Aligned x.m _
    rw [←u.roots]; exact v.ordered.mul (Track.aligned ξ.path).inverse
  · intro i b
    rw [ξ.mates] at b
    exact (v.single i b).trans (u.seats i b)
  rw [v.sweep.law,u.internal,cast,←Matrix.mul_assoc (Polar.basis (A * ξ.top.A⁻¹)),
    basis_mul,Matrix.mul_assoc A ξ.top.A⁻¹,nonsing_inv_mul _ d,Matrix.mul_one]
  rw [show Sectional.diagonal ξ.top.m ξ.cross = ξ.cross from
    aligned_diag (aligned_diagonal ..)]

end
end FastLDMI.Tier.WeakPrice
