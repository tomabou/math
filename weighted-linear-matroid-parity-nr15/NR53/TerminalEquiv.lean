import NR53.OrientKeep

/-! At the end of a digit every stored physical axis is an endpoint of a real pair, even if some pair addresses changed in a previous pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}

def allLegs (τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n) :
    Fin p × Bool ≃ Fin n :=
  Equiv.ofBijective (layout τ).leg ⟨(layout τ).pair,by
    intro i
    obtain ⟨⟨k|k,b⟩,rfl⟩ := τ.place.surjective i
    · exact ⟨(k,b),rfl⟩
    · exact (notMem_empty _ k.property).elim⟩

theorem domain (τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n)
    (J K : Selection p) :
    (allLegs τ) '' exchanged J K = (layout τ).domain (J ∆ K) ∅ := by
  ext i
  obtain ⟨⟨j,b⟩,rfl⟩ := (allLegs τ).surjective i
  have im (t) : allLegs τ t ∈ (allLegs τ) '' exchanged J K ↔ t ∈ exchanged J K := by
    constructor
    · rintro ⟨u,l,g⟩
      exact (allLegs τ).injective g ▸ l
    exact fun h => ⟨_,h,rfl⟩
  rw [im]
  change ((j ∈ J \ K ∨ j ∈ K \ J) ↔ (layout τ).leg (j,b) ∈ (layout τ).used (J ∆ K) ∅)
  rw [Restart.used_iff,mem_symmDiff,mem_sdiff,mem_sdiff]

theorem source (q : Source A w J ∅ τ C s z)
    (u : Names (layout τ) v) (sync : InSync (layout τ) C s x)
    (side : Restart.Oriented J v x) :
    Represents A J (allLegs τ) (Recording.label τ) C s := by
  refine ⟨full_iff_pairs.mp q.base.basis,?_,?_,?_⟩
  · rintro ⟨i,b⟩
    have t := side i
    rw [u.tip] at t
    have y : s ((layout τ).leg (i,false)) = if i ∈ J then 1 else -1 := by
      rw [← sync.axes]
      exact if_congr t rfl rfl
    change s ((layout τ).leg (i,b)) = _
    cases b
    · exact y
    · exact (sync.pair i).symm.trans y
  · rintro ⟨i,b⟩ ⟨j,c⟩ y
    have e : i = j := (Prod.mk.inj y).1
    change Recording.label τ (τ.place (.inl i,b)) = Recording.label τ (τ.place (.inl j,c))
    simp [Recording.label,Reprice.Task.name,e]
  · intro K
    rw [domain,q.base.test _ _ (empty_subset _),symmDiff_symmDiff_cancel_left,full_iff_pairs]

end NR53.Branched.Terminal
