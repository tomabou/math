import FastLDMI.Blocking.Pipe.Tree.NeedleRun

/-! Selections stay projectively exact if the saved local matrix agrees on the old site. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

open MM.Schur (selector core)
variable {w : Flags N} {X : Arms.Site (Fin N) K} {g : Fin N → Fin N}

theorem same_test (e : MM.Schur.Chosen w f) (u : Arms.Agree A B (mask w)) :
    test A f p₀ = test B f p₀ := by
  have t : core A f = core B f := Matrix.ext fun i j =>
    u _ (selected_mem e i) _ (selected_mem e j)
  rw [test,test,t]

theorem same_answer (e : MM.Schur.Chosen w f) (s : mask w ⊆ S) (u : Arms.Agree A B S)
    (p : Fin k → K) (i : Fin N) (m : i ∈ S) :
    (B *ᵥ (selector K f *ᵥ p)) i = (A *ᵥ (selector K f *ᵥ p)) i := by
  change B i ⬝ᵥ _ = A i ⬝ᵥ _
  rw [dotProduct_comm,dotProduct_comm (A i)]
  exact Arms.support_dot (lift_supp e p) (fun j y => (u i m j (s y)).symm)

theorem fire_ok (a : Permit θ N q C) (e : MM.Schur.Chosen w f)
    (v : Arms.Restore.Used g A X (mask w)) (c : Arms.Clean g A X.zone)
    (r : Arms.Agree A B X.zone) (m : T ⊆ X.zone) :
    Arms.Restore.SameLine T (fire θ.wide B X.normal f).value
      (Arms.Restore.wire A X (mask w)) := by
  have n : 0 < k := by rw [e.card];exact card_pos.mpr v.packet.nonempty
  have t := v.packet.broken c
  obtain ⟨x,y,z⟩ := test_kernel e t X.normal
  obtain ⟨u,b⟩ := vector_spec a n y z
  simp only [fire,load_eq,←same_test e (r.sub v.packet.sub),response_eq]
  exact v.sameLine c ((test_iff e c.alt).mp u) (nonzero e b)
    (fun i w => same_answer e v.packet.sub r _ i (m w))

end Needle

end
end FastLDMI.Blocking.Tree
