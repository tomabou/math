import NR15.Flag.RibbonMenu

/-! The order of the old part is unchanged through the addition
of a batch of pale pairs. -/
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


theorem marker : Script.marked (act F P) i ↔ i ∈ Bundle.pool P.1 P.2 := by
  change flags (view P) i = true ↔ _
  constructor
  · intro a
    by_contra y
    have t : flags (view P) i = false := by
      apply scatter_off
      intro j h e
      exact y (e.symm ▸ Bundle.mem_pool.mpr ⟨_,valid (P:=P) h⟩)
    exact Bool.false_ne_true (t.symm.trans a)
  intro a
  obtain ⟨j,u⟩ := Bundle.mem_pool.mp a
  obtain ⟨k,h,_,e⟩ := all u
  rw [← e]
  exact scatter_on h (fun _ _ _ => rfl)

theorem place (p : k < (ord P).1) :
    Script.pinned (act F P) (address (view P) k) k :=
  ⟨p,tab_in _ (address (view P)) p⟩

theorem positioned (p : Script.pinned (act F P) i k) :
    located P.1 P.2 i ((ord P).2 k) := by
  have eq := (place (F:=F) (P:=P) p.1).2.symm.trans p.2
  rw [← eq]
  exact valid p.1

include g
theorem listed : Script.Listed (act F P) := by
  refine ⟨?_,?_⟩
  · intro i u j v h
    have a := mem_range.mp u
    have b := mem_range.mp v
    exact single g a b (((place (F:=F) (P:=P) a).2).symm.trans
      (h.trans (place (F:=F) (P:=P) b).2))
  intro i
  rw [marker]
  constructor
  · intro h
    obtain ⟨j,u⟩ := Bundle.mem_pool.mp h
    obtain ⟨k,w,_,rfl⟩ := all u
    exact ⟨_,place w⟩
  rintro ⟨k,p⟩
  exact Bundle.mem_pool.mpr ⟨_,positioned p⟩

omit g in
theorem order : Script.ahead (act F P) i j ↔ Bundle.earlier P.1 P.2 i j := by
  constructor
  · rintro ⟨k,l,u,v,d⟩
    exact ⟨_,_,positioned u,positioned v,sorted d v.1⟩
  rintro ⟨k,l,u,v,d⟩
  obtain ⟨i',a,p,rfl⟩ := all u
  obtain ⟨j',b,q,rfl⟩ := all v
  refine ⟨_,_,place a,place b,?_⟩
  rw [← p,← q] at d
  rcases lt_trichotomy i' j' with h|rfl|h
  · exact h
  · exact (lt_irrefl _ d).elim
  exact (d.not_ge (sorted h a).le).elim

end NR15.Flag.Ribbon

