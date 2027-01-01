import FastLDMI.Blocking.PricesRun
import FastLDMI.HI.Shell

/-!
# The entire cut accumulation is bounded by the round number

Choose a smallest cut containing the coordinate. By laminarity the
charges seen at that coordinate are exactly the charges at supersets of
this cut. The strict span inequality at its split tip proves a positive
remaining time. The argument works before and after removal of unused
auxiliary pairs.
-/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking.Regions

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {F : Frozen T I R K} {d : ℕ}

def Nested (F : Frozen T I R K) := ∀ e ∈ F.cuts, ∀ u ∈ F.cuts,
  e.1 ⊆ u.1 ∨ u.1 ⊆ e.1 ∨ Disjoint e.1 u.1

set_option synthInstance.maxSize 1800 in
theorem mass_range (l : Nested F) (t : ∀ e ∈ F.cuts, 0 ≤ F.atCut d e.1)
    (x : V T I R) : 0 ≤ F.mass x ∧ F.mass x ≤ d := by
  constructor
  · apply List.sum_nonneg
    intro y m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    split <;> omega
  let s := F.cuts.toFinset.filter (fun e => x ∈ e.1)
  by_cases a : s.Nonempty
  · obtain ⟨e,m,h⟩ := Finset.exists_min_image s (fun w => w.1.card) a
    obtain ⟨u,b⟩ := mem_filter.mp m
    have z := List.mem_toFinset.mp u
    have w : F.time d x = F.atCut d e.1 := by
      unfold Frozen.time Frozen.mass Frozen.atCut
      congr 2
      apply List.map_congr_left
      intro f k
      have eq : x ∈ f.1 ↔ e.1 ⊆ f.1 := by
        refine ⟨fun v => ?_,fun g => g b⟩
        have c := h f (mem_filter.mpr ⟨List.mem_toFinset.mpr k,v⟩)
        rcases l _ z _ k with p|p|p
        · exact p
        · exact (Finset.eq_of_subset_of_card_le p c).symm.subset
        exact False.elim (disjoint_left.mp p b v)
      simp only [eq]
    exact sub_nonneg.mp (show 0 ≤ F.time d x from w.symm ▸ t e z)
  have u : Clear F.cuts x :=
    fun e m i => a ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr m,i⟩⟩
  change HI.charge F.cuts x ≤ _
  rw [u.charge_zero]
  exact Int.natCast_nonneg _

variable [Field K] [Fintype T] [Fintype I] [Fintype R]
    {M : Mat (Axes T I) K} {clock : R → ℕ}

theorem prepared_mass (p : Prepared F M d clock) (x : V T I R) :
    0 ≤ F.mass x ∧ F.mass x ≤ d := by
  apply mass_range p.laminar _ x
  intro e he
  have c : ExistsCut F e.1 := ⟨e,he,rfl⟩
  obtain ⟨j,_,u⟩ := c.branch p.dual.proper
  obtain ⟨s,r,_⟩ := p.span _ he _ u
  exact s.trans r.le

theorem valid_mass (p : F.Valid M d) (x : V T I R) :
    0 ≤ F.mass x ∧ F.mass x ≤ d :=
  mass_range p.laminar (fun e he => (Node.time_bounds (.inl ⟨e,he,rfl⟩) p).1) x

end FastLDMI.Audit.Signed
