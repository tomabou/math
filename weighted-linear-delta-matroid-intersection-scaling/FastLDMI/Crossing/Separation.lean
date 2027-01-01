import FastLDMI.Crossing.Pieces

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


/-- The two inequalities are tested only on a nonempty set of pairs.
The threshold is one before reversal and zero after reversal. -/
structure Separates (P : Input V K) (Z : Finset V) (f : V → ℤ) (b : ℤ) : Prop where
  stable : Stable P.mate Z
  reg : Reg P.mat Z
  nonneg : 0 ≤ b
  lower : ∀ H ⊆ Z, H.Nonempty → Stable P.mate H → (∀ i ∈ H, P.mate i ≠ i) →
    Reg P.mat H → b ≤ ∑ i ∈ H, f i
  upper : ∀ H ⊆ Z, H.Nonempty → Stable P.mate H → (∀ i ∈ H, P.mate i ≠ i) →
    Reg P.mat (Z \ H) → ∑ i ∈ H, f i < b

variable {q : Pf.Cuts V} {f : V → ℤ} {bnd : ℤ} (w : Unroll.Path P U s)
open Harvest

theorem tag_nonempty : tag q i ≠ ∅ ↔ ∃ c ∈ q, i ∈ c := by
  simp [tag,← nonempty_iff_ne_empty,Finset.Nonempty]

def inner (q : Pf.Cuts V) (Z : Finset V) := Z \ cell q Z ∅

theorem inner_mem : i ∈ inner q Z ↔ i ∈ Z ∧ tag q i ≠ ∅ := by
  simp only [inner,cell,mem_sdiff,mem_filter]; tauto

theorem inner_cell {B : Pf.Cuts V} (e : B ≠ ∅) :
    cell q (inner q Z) B = cell q Z B := by
  ext i; simp only [cell,mem_filter,inner_mem]; grind

theorem sum_inner (q : Pf.Cuts V) (Z : Finset V) (f : V → ℤ) :
    ∑ i ∈ inner q Z, f i = ∑ B ∈ (inner q Z).image (tag q), ∑ i ∈ cell q Z B, f i := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (tag q)
    (show i ∈ inner q Z from hi)) f]
  apply sum_congr rfl
  intro B h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [← inner_cell (inner_mem.mp hi).2]
  rfl

theorem uncuttable (w : Unroll.Path P U s) (p : Alt P.mat) (r : Separates P Z f bnd)
    (u : ∀ c ∈ q, Stable P.mate c) (v : ∀ c ∈ q, ∀ i ∈ c, P.mate i ≠ i)
    (e : ∃ c ∈ q, (Z ∩ c).Nonempty) : ¬ Reg (Pf.masked (transformed w 0) q) Z := by
  intro h
  have cReg (B : Pf.Cuts V) : Reg P.mat (cell q Z B) :=
    (reg_stable w p (cell_stable r.stable u B)).mp (cell_reg h B)
  have fresh (i : V) (g : i ∈ inner q Z) : P.mate i ≠ i := by
    obtain ⟨c,hc,mi⟩ := tag_nonempty.mp (inner_mem.mp g).2
    exact v c hc i mi
  have live : (inner q Z).Nonempty := by
    obtain ⟨c,hc,i,hi⟩ := e
    exact ⟨i,inner_mem.mpr ⟨(mem_inter.mp hi).1,tag_nonempty.mpr ⟨c,hc,(mem_inter.mp hi).2⟩⟩⟩
  have cl : Stable P.mate (inner q Z) := by
    intro i; simp only [inner,mem_sdiff,r.stable i,cell_stable r.stable u ∅ i]
  have reg0 : Reg P.mat (Z \ inner q Z) := by
    rw [inner,Finset.sdiff_sdiff_eq_self (cell_sub _ _ _)]
    exact cReg _
  have lo (B : Pf.Cuts V) (hb : B ∈ (inner q Z).image (tag q)) :
      bnd ≤ ∑ i ∈ cell q Z B, f i := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    refine r.lower _ (cell_sub _ _ _) ⟨i,mem_filter.mpr ⟨(inner_mem.mp hi).1,rfl⟩⟩
      (cell_stable r.stable u _) ?_ (cReg _)
    rw [← inner_cell (inner_mem.mp hi).2]
    exact fun j hj => fresh _ (cell_sub _ _ _ hj)
  obtain ⟨B,hb⟩ := live.image (tag q)
  have t := r.upper (inner q Z) sdiff_subset live cl fresh reg0
  rw [sum_inner] at t
  exact t.not_ge ((lo B hb).trans (single_le_sum (fun A a => r.nonneg.trans (lo A a)) hb))


end
end FastLDMI.Crossing
