import FastLDMI.Blocking.FixedLoop

/-! Correctness of the materialized masks and the update of the current chart. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


open scoped symmDiff

theorem nil_spec (tt : Axis T) (ii : Axis I) :
    (emptyAnswer tt ii).value = (∅, ∅, 0) ∧ (emptyAnswer tt ii).cost ≤ 100 * width T I := by
  let ft := fun (_:T) => (⟨false,1⟩ : Result Bool)
  let fi := fun (_:I) => (⟨false,1⟩ : Result Bool)
  obtain ⟨ht,hc⟩ := Cells.mask_spec tt ft (k:=1) (by intros; rfl)
  obtain ⟨hi,hd⟩ := Cells.mask_spec ii fi (k:=1) (by intros; rfl)
  have ht' : (Cells.mask tt ft).value = ∅ := Finset.ext (fun x => by simp [ht,ft])
  have hi' : (Cells.mask ii fi).value = ∅ := Finset.ext (fun x => by simp [hi,fi])
  refine ⟨congrArg₂ Prod.mk ht' (congrArg (fun z => (z,0)) hi'),?_⟩
  change (Cells.mask tt ft).cost + (Cells.mask ii fi).cost + 5 ≤ _
  rw [width_eq]
  rw [Axis.length_eq] at hc hd
  omega

theorem remove_spec (tt : Axis T) (live t : Finset T) :
    (remove tt live t).value = live \ t ∧
    (remove tt live t).cost ≤ 30 * (tt.len+1) := by
  let f := fun i => (⟨decide (i ∈ live) && !(decide (i ∈ t)),4⟩ : Result Bool)
  obtain ⟨hx,hc⟩ := Cells.mask_spec tt f (k:=4) (by intros; rfl)
  refine ⟨?_, hc.trans (by omega)⟩
  ext i
  change i ∈ (Cells.mask tt f).value ↔ _
  simp [hx, f]

theorem request_spec (tt : Axis T) (ii : Axis I) (t : Finset T) (s : Finset I) :
    (request tt ii t s).value = axes t s ∧
    (request tt ii t s).cost ≤ 30 * width T I := by
  let f := Cells.pair t s
  let axis := tt.sum (ii.sum ii)
  obtain ⟨hx,hc⟩ := Cells.mask_spec axis f (k:=3) (Cells.pair_cost t s)
  refine ⟨?_, hc.trans (by rw [Axis.length_eq]; change 8+(7+3)*Fintype.card (Axes T I) ≤ 30*(Fintype.card (Axes T I)+1); omega)⟩
  ext i
  change i ∈ (Cells.mask axis f).value ↔ _
  rw [hx]
  rcases i with i | (i | i) <;> simp [f, Cells.pair,Cells.branch,Cells.atMask]

theorem combine_spec (tt : Axis T) (ii : Axis I) (t u : Finset T) (s q : Finset I) :
    (combine tt ii t u s q).value = (t ∪ u, s ∆ q) ∧
    (combine tt ii t u s q).cost ≤ 80 * width T I := by
  let f := fun i => (⟨decide (i ∈ t) || decide (i ∈ u),3⟩ : Result Bool)
  let k := fun j => (⟨xor (decide (j ∈ s)) (decide (j ∈ q)),3⟩ : Result Bool)
  obtain ⟨hx,hc⟩ := Cells.mask_spec tt f (k:=3) (by intros; rfl)
  obtain ⟨hy,hd⟩ := Cells.mask_spec ii k (k:=3) (by intros; rfl)
  have ht' : (Cells.mask tt f).value = t ∪ u := Finset.ext (fun x => by simp [hx,f])
  have hi' : (Cells.mask ii k).value = s ∆ q := by
    ext j
    by_cases h : j ∈ s <;> by_cases z : j ∈ q <;>
      simp [hy,k,mem_symmDiff,h,z]
  refine ⟨congrArg₂ Prod.mk ht' hi',?_⟩
  change (Cells.mask tt f).cost + (Cells.mask ii k).cost + 1 ≤ _
  rw [width_eq]
  rw [Axis.length_eq] at hc hd
  omega

theorem append_spec (tt : Axis T) (ii : Axis I) (a : Move T I) (z : Answer T I) :
    (append tt ii a z).value =
      (a.terminals ∪ z.1, a.pairs ∆ z.2.1, a.p.gains + z.2.2) ∧
    (append tt ii a z).cost ≤ 100 * width T I := by
  obtain ⟨hx,hc⟩ := combine_spec tt ii a.terminals z.1 a.pairs z.2.1
  have hp := width_pos (T:=T) (I:=I)
  simp only [append, hx]
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Blocking.Fixed
