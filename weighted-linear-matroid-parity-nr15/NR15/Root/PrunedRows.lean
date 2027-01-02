import NR15.Root.CompressClass

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

/-- A dedicated column whose source-one entry is zero can never occur. -/
structure Pruning (R V R' V' : Finset ℕ) (A : Columns F) : Prop where
  sub : V' ⊆ V
  part : R' = R \ (V \ V')
  vanish : ∀ i ∈ V, i ∉ V' → Vanish R (A i)

variable {R' V' : Finset ℕ}
variable (z : Pruning R V R' V' A)
include z

theorem Pruning.rows : R' ⊆ R := z.part.trans_le sdiff_subset

theorem Pruning.same (p : P ⊆ R') :
    Pair V A a b P ↔ Pair V' A a b P := by
  have eq (i) (m : i ∈ P) : i ∈ V ↔ i ∈ V' := by
    have u : i ∈ R' := p m
    rw [z.part] at u
    exact ⟨fun t => Classical.byContradiction fun q =>
      (mem_sdiff.mp u).2 (mem_sdiff.mpr ⟨t,q⟩),fun t => z.sub t⟩
  have g : P \ V = P \ V' := by ext; simp only [mem_sdiff]; grind
  have h : P ∩ V = P ∩ V' := by ext; simp only [mem_inter]; grind
  exact ⟨fun h₀ => ⟨g ▸ h₀.two,fun x m => h₀.inject x (h.symm ▸ m)⟩,
    fun h₀ => ⟨g.symm ▸ h₀.two,fun x m => h₀.inject x (h ▸ m)⟩⟩

theorem Pruning.includes (p : P ⊆ R) (t : Pair V A a b P) : P ⊆ R' := by
  rw [z.part]
  intro i m
  refine mem_sdiff.mpr ⟨p m,?_⟩
  intro n
  obtain ⟨v,d⟩ := mem_sdiff.mp n
  obtain ⟨x,w,_⟩ := t.interpolate (fun _ => 1) 0 0
  have q := w i (mem_inter.mpr ⟨m,v⟩)
  have e : Vanish P (A i) := fun _ h => z.vanish _ v d _ (p h)
  exact zero_ne_one ((e.right x).symm.trans q)

theorem Pruning.best (h : Best R' (Pair V' A a b) P) : Best R (Pair V A a b) P :=
  ⟨h.sub.trans z.rows,(z.same h.sub).mpr h.ok,
    fun _ u p => h.top _ (z.includes u p) ((z.same (z.includes u p)).mp p)⟩

theorem Pruning.fail (h : ¬ ∃ P ⊆ R', Pair V' A a b P) :
    ¬ ∃ P ⊆ R, Pair V A a b P :=
  fun ⟨_,u,p⟩ => h ⟨_,z.includes u p,(z.same (z.includes u p)).mp p⟩

end Symbol
end NR15.Root.Flag
