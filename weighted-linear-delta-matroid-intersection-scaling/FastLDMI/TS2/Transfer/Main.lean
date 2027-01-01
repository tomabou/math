import FastLDMI.TS2.Transfer.Back
import FastLDMI.TS2.Oracle.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Recursive Launch Border
variable {K : Type} [Field K] {m n : ℕ}
    {α g : Recursive.Labels m → K} {D : Finset (Fin m)} {A : PairTable m K}
    {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}
    {X : Info (Space m) K} {Q : Fin n → Finset (Space m)}
    {Z : Fin n → Finset (Recursive.Labels m)}

theorem minimum (v : KernelTest A (D.disjSum D) α g)
    (x : Recursive.Result m K) :
    ∃ E : Finset (Fin m), KernelTest A (E.disjSum E) α g ∧
      Best A x.face.chart α g (Border.bill x.face.chart E) := by
  classical
  let U := univ.filter (fun s : Finset (Fin m) => KernelTest A (s.disjSum s) α g)
  obtain ⟨E,k,r⟩ := U.exists_min_image (Border.bill x.face.chart)
    ⟨D,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  exact ⟨E,(mem_filter.mp k).2,fun i w => r i (mem_filter.mpr ⟨mem_univ _,w⟩)⟩

theorem pure (p : Reached A w α x y L c) (d : Genuine.Open (Border.signal x α) All y.toBed L X) :
    (slots y.toBed X).Pure (X.contact y.toBed id) :=
  blank p.final.forest.toSurface d (p.packet 0).alt p.honest

theorem offers (p : Reached A w α x y L c) (d : Genuine.Open (Border.signal x α) All y.toBed L X)
    (cover : ∀ J r, (slots y.toBed X).Success (X.contact y.toBed id)
      (X.contact y.toBed id (Launch.main m)) J r →
      ∃ i, (slots y.toBed X).Success (X.contact y.toBed id)
        (X.contact y.toBed id (Launch.main m)) (Q i) r)
    (whole : ∀ i, Whole (Oracle.home m) (Z i))
    (value : ∀ i, (∃ r, (slots y.toBed X).Success (X.contact y.toBed id)
      (X.contact y.toBed id (Launch.main m)) (Q i) r) → Z i = ((Q i).biUnion X.output).toRight) :
    Oracle.Offers A α w Z := by
  refine ⟨whole,?_⟩
  intro D g test
  obtain ⟨E,t,b⟩ := minimum test x
  have a := p.packet g
  have z := p.lower b (p.room E).le
  obtain ⟨J,j⟩ := forward a p.final.forest d z ((translate_test p.valid α g E).mpr t)
    (by rw [add_sub_cancel_right];rfl)
  obtain ⟨i,w⟩ := cover _ _ j
  obtain ⟨_,m,u⟩ := backward a p.final.forest d z w
  rw [add_sub_cancel_right] at u
  obtain ⟨F,v⟩ := (Arbor.paired x.face.chart _).mp m.1
  rw [v] at m u
  have k : Border.bill x.face.chart F ≤ Border.bill x.face.chart D :=
    le_trans (le_of_eq u) (b D test)
  have e : Z i = F.disjSum F := by rw [value i ⟨_,w⟩,v];ext;simp only [axes,mem_toRight,inr_mem_disjSum]
  refine ⟨i,?_,?_⟩
  · rw [e]
    exact (translate_test p.valid α g F).mp m
  rw [e]
  simpa only [Oracle.extract,toRight_disjSum,Compress.score] using p.priority k


end
end FastLDMI.TS2.Transfer
