import NR15.Tier.OAFirst
/-! At a hub-only piece the output is the hub itself. A single
highest feasible arm suffices, even with many possible exits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

def Peak (K : Matrix I I F) (h : I → I) (S T : Finset I)
    (f : I → F) (ρ ι : I → ℕ) (i : I) : Option (I × Finset I) → Prop
  | none => ∀ k ∈ S, k ≠ i → ∀ Y, ¬Ends K h T f k Y
  | some (j,Y) => j ∈ S ∧ j ≠ i ∧ Probe K h T f ρ ι j (some Y) ∧
      ∀ k ∈ S, k ≠ i → ∀ Z, Ends K h T f k Z → ρ k ≤ ρ j

def secondRow (F : Type) [Field F] (i : I) : Option (I × Finset I) → Sequence I F
  | none => []
  | some (j,Y) => [(axis F i,{i,j} ∪ Y)]

theorem restricted (u : UnitStar h i S) (m : Live h S X) :
    ∃ k ∈ S, k ≠ i ∧ X = {i,k} := by
  have t := inter_eq_left.mpr m.1
  obtain ⟨k,h,y,p⟩ := u.subset m.2.1 (t.symm ▸ m.2.2)
  exact ⟨k,h,y,t.symm.trans p⟩

theorem arm {k : I} (u : UnitStar h i S) (p : StarOrder h ι)
    (m : j ∈ S) (l : k ∈ S) (n : j ≠ i) (lo : ρ i ≤ ρ j) (b : Higher h ρ ι {i,j} {i,k}) (t : ρ k ≤ ρ j) :
    k = j := by
  have a : ι j = ι k := (p _ _).mpr (((u.2 _).mp m).trans ((u.2 _).mp l).symm)
  rcases b j (mem_insert_of_mem (mem_singleton_self _)) with z|⟨v,g,r⟩
  · exact (mem_singleton.mp ((mem_insert.mp z).resolve_left n)).symm
  rcases mem_insert.mp g with rfl|g
  · exact (r.elim (fun d => d.2.not_ge lo) (fun y => y.1 (mem_insert_self ..))).elim
  rw [mem_singleton.mp g] at r
  exact (r.elim (fun y => y.2.not_ge t) (fun y => y.2.ne a)).elim

end NR15.Tier.OA
