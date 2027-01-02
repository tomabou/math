import NR15.Root.HallSupply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

theorem Trial.preview (d : Supply h R V e J D X H) (n : D.card = 2)
    (b₀ : Nonsingular K (attempt X (D.image (out e)) t)) :
    ∃ v, test K V e t (blend e H V v) H ∧ Bay.Rays K H V (model e V X) (weight e)
      (blend e H V v) := by
  have p := w.plan d.sub (d.units.symm ▸ n) d.away
  have y := w.chosen_at d.proper
  have b : Nonsingular K (Bay.whole H (model e V X) t) := by
    rw [w.union_eq d.sub d.proper,d.all,coins,d.units]
    exact b₀
  obtain ⟨v,z⟩ := y.take (weight e)
  have r : Bay.At K H V (model e V X) (weight e) (blend e H V v) := by
    have both (j) (m : j ∈ H ∩ V) :
        Rad K (model e V X j) (blend e H V v j) ∧
        weight e j ⬝ᵥ blend e H V v j = 0 ∧ blend e H V v j ≠ 0 := by
      by_cases a : j ∈ change H V e
      · rw [blend,ite_eq_left a]; exact ⟨z.radical _ m,z.quiet _ m,z.nonzero _ m⟩
      have q := fun p => a (mem_change.mpr ⟨m,p⟩)
      rw [blend,ite_eq_right a,d.proper.same _ m q]
      have h := (w.second_ray (mem_inter.mp m).2 q).2
      exact ⟨h.rad,h.orth,h.ne⟩
    exact ⟨fun _ m => (both _ m).1,fun _ m => (both _ m).2.1,fun _ m => (both _ m).2.2⟩
  exact ⟨v,p.force y r (w.display d.sub d.away _) b⟩

end NR15.Root.Hall
