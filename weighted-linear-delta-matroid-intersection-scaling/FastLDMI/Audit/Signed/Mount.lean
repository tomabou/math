import FastLDMI.Audit.Signed.Archive
import FastLDMI.Mount.Code

/-! # Mounting the price array in the physical store -/
open LDMI Matrix Finset Sum
namespace FastLDMI.Audit.Signed
open Arbor

variable {T I K : Type} {A : Matrix (Axes T I) (Axes T I) K}
    {q : Axes T I → ℤ} {b : ℤ}

theorem mounted [DecidableEq T] [DecidableEq I] (A : Matrix (Axes T I) (Axes T I) K) [Field K] (h : Box q b) :
    Filed (Mount.materialize A q) (2*b) := by
  intro i v w
  have f : below i ((Mount.materialize A q).nodes ((Mount.materialize A q).m i)) = [] := by
    change below i (Mount.twigs A (Mount.head i)) = []
    rcases i with _|(_|_) <;> rfl
  change v ∈ 2*q i :: below i
    ((Mount.materialize A q).nodes ((Mount.materialize A q).m i)) at w
  rw [f,List.mem_singleton] at w
  rw [w]
  have t := abs_le.mp (h i)
  exact abs_le.mpr (by constructor <;> omega)

theorem build [Field K] [DecidableEq K] [Fintype T] [Fintype I]
    [DecidableEq T] [DecidableEq I]
    {d : Axis (Axes T I)} {x : Store (Axes T I) K} {k : ℕ}
    (e : (Mount.Program.build K d).run (A,q) x k) (h : Box q b) :
    k ≤ 768*(d.len+1)^2 ∧ Filed x (2*b) ∧ ∀ i, x.q i = q i + q i := by
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨(Mount.Program.build K d).bounded _,mounted A h,fun i => two_mul _⟩

end FastLDMI.Audit.Signed
