import FastLDMI.Global.Finder.Released

/-! # Each price change prepends at most one record before openings -/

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

variable {m : V → V}

theorem same_group (z : Arbor.Change P x L d u) (C : Finset V) (i : V)
    (n : ¬Many x d (rename x d i) ∨ d.mode i ≠ .full) :
    rename x d i = x.m i ∧
      Meter.group C (rename x d) (rename x d i) = Meter.group C x.m (x.m i) := by
  have w := (z.old_region (z.fixed i) (by rw [z.same (z.rename_group i)]; exact n)).2
  have a : x.m i = rename x d i := by
    change (fun j => x.m j = rename x d i) i
    rw [w]
  refine ⟨a.symm,?_⟩
  rw [Meter.group,Meter.group]
  apply filter_congr
  intro j _
  rw [a]
  exact Iff.of_eq (congrFun w.symm j)

theorem nested_group (z : Arbor.Change P x L d u) (C : Finset V) (i : V) :
    Meter.group (Meter.group C (rename x d) (rename x d i)) x.m (x.m i) =
      Meter.group C x.m (x.m i) := by
  ext j
  simp only [Meter.group,mem_filter,z.rename_iff]
  exact ⟨fun x => ⟨x.1.1,x.2⟩,fun w => ⟨⟨w.1,by rw [← z.stable j,w.2,z.stable]⟩,w.2⟩⟩

theorem path_layer (z : Arbor.Change P x L d u) (C : Finset V) (m : V → V) (i : V) :
    path C x i <:+ path C (Grove.layer C m x d u) i := by
  change _ <:+ line i (Meter.group C (rename x d) (rename x d i)) (rename x d i)
    (Grove.node C m x d u (rename x d i))
  rw [Grove.node,z.same (z.rename_group i)]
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

end Path

end
end FastLDMI.Global.Finder
