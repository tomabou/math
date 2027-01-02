import NR15.Flag.SlotMatching

/-! The representative assignment covers every physical coordinate
of a valid star, including the pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





variable {y : Publication F N L} {d : Ledger F N L}
  {q₀ : Tagged F (Fin N) L}


namespace Ledger
variable [Fintype U] {a : d.Slot → Fin N}
    (c : Calendar A τ f pay s R p h P T Q)
    (v : d.Valid (Q k) (R.hub k) p s)
    (l : Matching (R.hub k) d a)

include c v
theorem total :
    Fintype.card d.Slot = #(univ.filter (fun i => R.ofAxis i = k)) := by
  have h := length (c.data.saved.shape c.data.odd) c.labels.1.forgetful v
  have y : univ.filter (fun i => R.ofAxis i = k) = insert (R.hub k) (arms R k) := by
    ext i
    simp only [arms,mem_insert,mem_filter,mem_univ,true_and]
    by_cases t : i = R.hub k
    · simp [t,R.own]
    simp [t]
  have n : R.hub k ∉ arms R k := by simp [arms]
  rw [y,card_insert_of_notMem n]
  simp [Ledger.Slot,h]

include l
theorem Matching.belongs (i : d.Slot) : R.ofAxis (a i) = k := by
  cases i with
  | none => rw [l.pivot,R.own]
  | some j => exact (inside (c.data.saved.shape c.data.odd) c.labels.1.forgetful
      v j _ (l.nonzero j)).1

theorem Matching.all (i : Fin N) (r : R.ofAxis i = k) : ∃ j, a j = i := by
  have e : univ.image a = univ.filter (fun i => R.ofAxis i = k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,l.belongs c v _⟩
    rw [card_image_of_injective _ l.inj,card_univ,total c v]
  have y : i ∈ univ.image a := e.symm ▸ (mem_filter.mpr ⟨mem_univ _,r⟩)
  obtain ⟨j,_,rfl⟩ := mem_image.mp y
  exact ⟨j,rfl⟩

end Ledger
end NR15.Flag.Ordered

