import FastLDMI.Tier.WeakPrice.Clip

/-! # Reduction to a budget certificate on a single active label -/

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


def seats (σ g : V → V) (h i : V) := if σ i = i then h else g i

def Shield (x : Store V K) (σ : V → V) (X F : Matrix V V K)
    (p : V → ℤ) (c : V → Prop) (i : V) :=
  ∃ A T : Matrix V V K, IsUnit A.det ∧ Trial.EqualOn c T (splice F + X) ∧
    ∀ {L J w}, Live (seats σ x.m i) L J (setPrice σ x.q p) w →
      ∃ q, Budget (Polar.basis A * (slide T * L)) J q w

theorem forward_empty (a : IsUnit A.det) (z : Shows (L * graph J 0) ∅) :
    Shows (Polar.basis A * L * graph J 0) ∅ := by
  rw [Matrix.mul_assoc,shows_iff]
  intro v h
  apply shows_iff.mp z
  rw [mom_eq]
  rw [mom_eq,←mulVec_mulVec,basis_mv] at h
  have u : IsUnit (A⁻¹)ᵀ.det := by rw [det_transpose]; exact isUnit_nonsing_inv_det _ a
  exact unit_iff.mp u _ h

theorem seat_merge (v : Cache P Y All x L) (h : V) : Merges x.m (seats P.mate x.m h) := by
  intro i j n
  by_cases a : P.mate i = i
  · rw [v.isolated trivial a trivial n.symm]
  by_cases b : P.mate j = j
  · rw [v.isolated trivial b trivial n]
  rw [seats,if_neg a,seats,if_neg b,n]

theorem shielded (v : Cache P Y All x L) (a : Merges x.m g)
    (z : Aligned g F) (k : PairAt P.mate i j)
    (h : g i = g j) (d : Admits P (slide (splice F + Sectional.diagonal g X) * L) {i,j} J)
    (u : Shield x P.mate X F p (fun t => g t = g i) i) :
    0 ≤ fee (fun t => g t = g i) P J + p i + p j := by
  let c := fun t => g t = g i
  obtain ⟨A,T,b,e,f⟩ := u
  have w : seats P.mate x.m i i = seats P.mate x.m i j := by
    rw [seats,if_pos k.first,seats,if_pos k.second]
  have r : Closed x.m c := fun _ _ t => (Closed.level g i) (a t)
  obtain ⟨q,y⟩ := f (start v r d.1 k (seat_merge v i) w rfl h.symm p)
  apply y.empty
  apply forward_empty b
  apply extend_link
  have l : Aligned g (splice F + Sectional.diagonal g X) := by
    have j : LocalTo g F := z
    rw [splice,sub_eq_add_neg]
    exact (j.add j.tr.neg).add (aligned_diagonal g X)
  have t := l.split (Closed.level g i)
  have o := (sheet_group v).split r
  have s := ((chart_partition ((split_slide t).mul o)).mp d.2).1
  rw [part_mul (split_slide t) o,part_slide t,within_empty] at s
  have eq : Sectional.keep c T = Sectional.keep c (splice F + Sectional.diagonal g X) := by
    ext t j
    by_cases u : c t ∧ c j
    · rw [keep_same u.1 u.2,keep_same u.1 u.2,e _ _ u.1 u.2,Matrix.add_apply,Matrix.add_apply,
        diagonal_in (Eq.trans u.1 (Eq.symm u.2))]
    exact (if_neg u).trans (if_neg u).symm
  rw [eq]
  exact s

end
end FastLDMI.Tier.WeakPrice
