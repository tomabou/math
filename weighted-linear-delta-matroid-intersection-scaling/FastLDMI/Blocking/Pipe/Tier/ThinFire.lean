import FastLDMI.Blocking.Pipe.Tier.Normals

/-! The explicitly gathered compressed direction is in the original projective class on every residual coordinate of the group. -/

namespace FastLDMI.Blocking.Tree.Tier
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

variable {s : Latch (Fin N)} {W X Y Q : Finset (Fin N)}
  {D E : Sq K N} {x₀ x₁ x₂ : Physical N K}

open MM.Schur (selector Chosen)
open Arms.Restore
namespace Stretch
variable {f : Fin N → K} {v₀ : Fin k → K} {y : Fin k → Fin N} {w : Flags N}
  {τ : MM.Seed} {g : Fin N → Fin N} {G₀ : Site (Fin N) K}

theorem adjusted_test (h : Chosen w y) (t : mask w = s.trim Y)
    (m : Arms.Agree A B Y) (f : Fin N → K) :
    Needle.test B y (s.normal B Y f) = Needle.test A y (s.normal A Y f) := by
  have v : mask w ⊆ Y := by rw [t];exact s.trim_sub
  have e : s.normal B Y f ∘ y = s.normal A Y f ∘ y := by
    funext i
    simp only [Function.comp_apply,Latch.normal]
    apply congrArg (f (y i) + ·)
    exact sum_congr rfl fun j u => congrArg (f j * ·)
      (m.symm _ (s.mem_links.mp u).2.2 _ (v (Needle.selected_mem h i)))
  rw [Needle.same_test h (m.symm.sub v),Needle.test,Needle.test,e]

theorem fire_line (a : Permit θ N q C) (h : Chosen w y) (t : mask w = s.trim Y)
    (v : Used g A G₀ Y) (m : Arms.Agree A B G₀.zone) (c : Arms.Clean g A G₀.zone)
    (d : s.Sound A G₀.zone) (l : S ⊆ G₀.zone \ Y) :
    SameLine S (Needle.fire θ.wide B (s.normal B Y G₀.normal) y).value (Arms.Restore.wire A G₀ Y) := by
  have r := v.packet.sub
  have b := Latch.broken d r (v.packet.broken c)
  have n : 0 < k := by rw [h.card,t];exact card_pos.mpr (Latch.active d r (v.packet.broken c))
  have k₀ : mask w ⊆ G₀.zone := by rw [t];exact s.trim_sub.trans r
  have p : Broken A (mask w) := by rwa [t]
  obtain ⟨x,j,z⟩ := Needle.test_kernel h p (s.normal A Y G₀.normal)
  obtain ⟨u,e⟩ := Needle.vector_spec a n j z
  have f := (Needle.test_iff h c.alt).mp u
  rw [t] at f
  simp only [Needle.fire,Needle.load_eq,adjusted_test h t (m.sub r),Needle.response_eq]
  refine v.sameLine c (Latch.extend d r c.alt f)
    (Latch.bend_injective f.1.1 (Needle.nonzero h e)) ?_
  intro i a
  have h₀ := mem_sdiff.mp (l a)
  refine (Needle.same_answer h k₀ m _ i h₀.1).trans ?_
  exact (Latch.idle_row d c.alt r _ h₀.1
    (fun w => h₀.2 (s.pairs_sub (mem_union_right _ w)))).symm

end Stretch

end
end FastLDMI.Blocking.Tree.Tier
