import FastLDMI.MM.B14
import FastLDMI.MM.Rank

/-!
# Matrix kernels for blocking and scaling

The same fixed tables work over all fields. The algorithmic data in
`Kernels` are finite integers, independent of the input field and size.
All real constants appear only in the complexity statements.
-/

namespace FastLDMI.MM
open Schur

structure Kernels where
  wide : Seed
  thin : Seed
  menu : Bank

/-- Correctness, termination, and costs of one fixed family of kernels. -/
structure Realizes (g : Kernels) (ε S T B C : ℝ) : Prop where
  positive : 0 < ε
  wide : Certified g.wide 1 1 1 (9/4+ε) S
  thin : Certified g.thin 1 1 (1/2) (2+ε) T
  schur : Performance g.wide (9/4+ε) B
  menu : Bank.Performance g.menu ε C

theorem matrix_kernels {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Kernels) (S T B C : ℝ), Realizes g ε S T B C := by
  obtain ⟨s,S,h⟩ := square hε
  obtain ⟨t,T,k⟩ := narrow hε
  obtain ⟨B,b⟩ := performance h (by linarith)
  obtain ⟨d,C,c⟩ := Bank.exists_bank hε
  exact ⟨⟨s,t,d⟩,S,T,B,C,hε,h,k,b,c⟩

namespace Realizes
variable {g : Kernels} {ε S T B C : ℝ} {F : Type} [Field F] [DecidableEq F]
  {m n : ℕ}

theorem report (h : Realizes g ε S T B C) (A : Rect F m n) :
    Scaling.Task.Deterministic (eliminateTask (F := F) (m := m) (n := n) g.wide) ∧
    ∃ z t, eliminateTask g.wide A z t ∧ ValidReport A z ∧ z.2.2 = A.rank ∧
      (∀ r (hr : r ≤ m), (A.submatrix (Fin.castLE hr) id).rank =
        (marks z.2.1.1 hr).card) ∧
      (∀ r (hr : r ≤ n), (A.submatrix id (Fin.castLE hr)).rank =
        (marks z.2.1.2 hr).card) ∧
      (t:ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε) := by
  obtain ⟨z,t,run,v,le⟩ := eliminate_total h.schur.good A
  exact ⟨eliminate_deterministic _,z,t,run,v,v.rank,
    fun _ => v.row_rank,fun _ => v.column_rank,(Nat.cast_le.mpr le).trans (h.schur.bound F m n)⟩

theorem pivot (h : Realizes g ε S T B C) (A : Sq F m) (b : Flags m) :
    Scaling.Task.Deterministic (compressedTask (F := F) (m := m) g.wide g.menu) ∧
    ∃ z t, compressedTask g.wide g.menu (A,b) z t ∧ PivotResult A b z ∧
      (t:ℝ) ≤ factor B C ε * min (first (m+1) (mask b).card ε) (second (m+1) (mask b).card ε) := by
  obtain ⟨z,t,run,v,le⟩ := compressed_total h.schur.good h.menu.good A b
  have hk := (compact_chosen b).le
  rw [(compact_chosen b).card] at hk
  exact ⟨compressed_deterministic _ _,z,t,run,v,(Nat.cast_le.mpr le).trans
    (compact_both h.positive h.schur h.menu F hk)⟩

end Realizes
end FastLDMI.MM
