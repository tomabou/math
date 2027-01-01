import FastLDMI.Global.Finder.Orient

/-! # A single unit advance can only remove the old outermost frame -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}
theorem path_stage (z : Arbor.Change P x L d u) (C : Finset V) (m : V → V) (i : V) :
    path C x i <:+ path C (stage m x d u) i := by
  change _ <:+ line i (Meter.group C (rename x d) (rename x d i)) (rename x d i)
    (Arbor.replace m x d u (rename x d i))
  rw [Arbor.replace,z.same (z.rename_group i)]
  cases v : d.mode i with
  | off =>
    obtain ⟨e,p⟩ := same_group z C i (.inr (by rw [v];decide))
    rw [p,e]; exact ⟨[],rfl⟩
  | pin =>
    obtain ⟨e,p⟩ := same_group z C i (.inr (by rw [v];decide))
    rw [p,e,path]
    cases x.nodes (x.m i) <;> exact ⟨[],rfl⟩
  | full =>
    simp only
    split
    · rw [line,nested_group z]
      exact ⟨[_],rfl⟩
    rename_i n
    obtain ⟨e,p⟩ := same_group z C i (.inl n)
    rw [p,e,path]
    cases x.nodes (x.m i) <;> exact ⟨[],rfl⟩

theorem path_advance (z : Arbor.Change P x L d u) (i : V) :
    Loss 1 (path univ x i) (path univ (Arbor.advance P.mate x d u) i) := by
  rw [Arbor.advance,path_release z.pending]
  have t := Loss.of_suffix (path_stage z univ P.mate i)
  split
  · exact (t.trans (t:=1) ⟨by decide,by simp⟩).mono (by decide)
  exact t.mono (by decide)

end Path

end
end FastLDMI.Global.Finder
