import FastLDMI.Tier.WeakPrice.Join

/-! # Any origin-preserving solution of the isolated bottom layers fixes each seat -/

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


theorem head_one (u : Cache P Y All x L) (h : P.mate i = i) :
    L (inl i) (inl i) = 1 := by
  have s : Span (region All x.m (x.m i)) (fun _ : Unit => i) := by
    refine ⟨fun _ _ _ => rfl,fun _ => ⟨trivial,rfl⟩,?_⟩
    exact fun j b => ⟨(),(u.isolated trivial h trivial b.2).symm⟩
  have a := (u.faces i trivial).point (by rw [u.single trivial h,h]) s x.q
  have d : block (fun _ : Unit => i) L = 1 := a.map
  have y := congrArg (fun z : Polar.Change Unit K => z (inl ()) (inl ())) d
  exact y.trans (one_apply_eq _)

theorem stationary_of (v : Cache P Y All x L) (u : Cache Q Z All y M)
    (m : Q.mate = P.mate) (a : Aligned x.m A)
    (w : slide y.B * M = Polar.basis A * L) :
    Stationary P.mate A := by
  have r (i : V) (z : P.mate i = i) (j : V) (e : i ≠ j) : A i j = 0 :=
    by_contra fun n => e (v.isolated trivial z trivial (a n).symm).symm
  have s (i : V) (z : P.mate i = i) : A i i = 1 := by
    have b : (slide y.B * M) (inl i) (inl i) = 1 := by
      rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp [slide,one_apply,head_one u (i:=i) (by rw [m,z])]
    rw [w,Matrix.mul_apply,Fintype.sum_sum_type] at b
    have y : (∑ j, A i j * L (inl j) (inl i)) = 1 := by
      simpa [Polar.basis] using b
    rw [sum_eq_single i (fun j _ p => by rw [r i z j (Ne.symm p),zero_mul])
      (fun e => (e (mem_univ _)).elim),head_one v z,mul_one] at y
    exact y
  constructor
  · intro i z j
    by_cases p : i = j
    · rw [p,s j (p ▸ z),one_apply_eq]
    rw [r _ z _ p,one_apply,if_neg p]
  intro i z j
  by_cases p : j = i
  · rw [p,s i z,one_apply_eq]
  have b : A j i = 0 := by_contra fun n => p (v.isolated trivial z trivial (a n))
  rw [b,one_apply,if_neg p]

theorem blank_between (q : Clean σ g) (e : Aligned g X) (a : Alt X) :
    Blank σ X := by
  intro i h j
  by_contra n
  exact n (by rw [q.2 i h j (e n).symm,a.diag])

end
end FastLDMI.Tier.WeakPrice
