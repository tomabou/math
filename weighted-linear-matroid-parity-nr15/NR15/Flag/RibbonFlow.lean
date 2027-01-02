import NR15.Flag.RibbonList

/-! The identity part has constant setup and switching charge.
Appending the white prefix pays only in the two-colour mode. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {P : Menu} {x : Input F}
    (g : Set.InjOn (name P.1) (range (Bundle.count P.1)))
    (below : ∀ i < Bundle.count P.1, name P.1 i < n)


include g below in
theorem flow : Flow P.1 P.1 P.2 n (act F P) :=
  ⟨listed g,fun _ => marker.mp,fun _ a => by
    refine ⟨marker.mp a,?_⟩
    obtain ⟨j,p,_,rfl⟩ := Bundle.mem_pool.mp (marker.mp a)
    exact below _ p,fun _ a _ => marker.mpr a,fun _ _ _ _ => order.mpr,fun _ _ => order.mp⟩

theorem charge : Query.charge (probe F j) = 1 := by
  change ((0:ℕ):ℝ) + ((0:ℕ):ℝ) + 1 = _
  simp

theorem switches : Script.switches (act F P) ≤ 1 := by
  let x := Static.original (Script.alone (act F P)) 0
  have h : Loom.edges x 0 ⊆ {Loom.rows x-1} := by
    intro i w
    obtain ⟨_,a⟩ := mem_filter.mp w
    have e := a.resolve_right (fun p => p rfl)
    exact mem_singleton.mpr (by omega)
  exact (card_le_card h).trans (card_singleton _).le

include below in
theorem bound : Charge P.1 P.2 n (act F P) 1 := by
  refine ⟨?_,switches,?_⟩
  · have h : Bundle.fresh P.1 P.2 n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i m
      obtain ⟨q,l⟩ := mem_filter.mp m
      obtain ⟨j,p,_,rfl⟩ := Bundle.mem_pool.mp q
      exact l.not_gt (below _ p)
    rw [h,card_empty]
    decide
  change Query.charge (probe F 0) ≤ _
  simp [charge]

include g in
theorem fee (h : located P.1 P.2 i j) :
    Roster.rate (board (F:=F) (view P)) j = Bundle.price P.1 j := by
  change Wires.rates (table P.1 (links F (view P))).1
    (Wires.unit (table P.1 (links F (view P))) (name P.1 j)) = _
  rw [h.2.2,(reads (F:=F) g h).2]
  rfl

end NR15.Flag.Ribbon

