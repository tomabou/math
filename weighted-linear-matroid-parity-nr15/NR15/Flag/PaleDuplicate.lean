import NR15.Flag.PaleBatchResult
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run
open NR15.Flag.Numerical NR15.Root.DNS Bundle Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {k l n m i j : ℕ} {P : Mem ℕ} {a b : Input F}


structure Duplicate (P : Mem ℕ) (a b : Input F) : Prop where
  handle_eq : handle b = handle a
  base_eq : base b = base a
  pairs_eq : pairs b = pairs a
  seat_eq : seat b = seat a
  exit_eq : exitPrice b = exitPrice a
  lines : ∀ i < pairs a, (row b i).1 = (row a i).1
  first : ∀ i < pairs a, (row b i).2.1.1 = P (row a i).2.1.1
  next : ∀ i < pairs a, (row b i).2.1.2.1 = P (row a i).2.1.2.1
  serial : ∀ i < pairs a, (row b i).2.1.2.2 = (row a i).2.1.2.2
  prices : ∀ i < pairs a, (row b i).2.2 = (row a i).2.2

namespace Duplicate
variable (v : Duplicate P a b)
include v

theorem width_eq : width b = width a := congrArg (2*·) v.pairs_eq

theorem list_eq : list b = list a := by
  funext i
  rw [list,list,v.pairs_eq]
  by_cases h : i < pairs a
  · rw [tab_in _ _ h,tab_in _ _ h,v.handle_eq,v.lines _ h]
  rw [tab_out _ _ (not_lt.mp h),tab_out _ _ (not_lt.mp h)]

theorem read_eq (i : ℕ) : read (bundle b) i = read (bundle a) i := by
  simp only [read,bundle,v.list_eq]

theorem rates_eq : rates (bundle b) = rates (bundle a) := by
  funext j
  by_cases h : j < width a
  · have e : j / 2 < pairs a := by unfold width at h;omega
    rw [amount (h.trans_eq v.width_eq.symm),amount h,v.read_eq,v.prices _ e]
  have l := (not_lt.mp h)
  exact (tab_out _ (price (bundle b)) (v.width_eq.le.trans l)).trans
    (tab_out _ (price (bundle a)) l).symm

theorem packets : (run b).1.1 = (run a).1.1 := by
  change Fringe.finish (install (bundle b)) = Fringe.finish (install (bundle a))
  have t := v.rates_eq
  simp only [bundle] at t
  simp only [install,bundle,v.handle_eq,v.base_eq,v.width_eq,v.seat_eq,v.exit_eq,t]

theorem tags (h : TagTree.Agrees (run a).1.2 (old b) (base a + width a)) :
    (run b).1.2 = old b := by
  funext j
  by_cases e : ∃ i < width a, j = base a + i
  · obtain ⟨i,l,rfl⟩ := e
    have c : i/2 < pairs a := by unfold width at l;omega
    have s : Batch.serial (bundle b) i = Batch.serial (bundle a) i := v.serial _ c
    have u := appended (s:=bundle b) (l.trans_eq v.width_eq.symm)
    change tree (bundle b) (base b + i) = _ at u
    rw [v.base_eq,v.read_eq,s] at u
    have z := (appended (s:=bundle a) l).symm.trans (h _ (Nat.add_lt_add_left l _)).symm
    exact u.trans ((congrArg (fun x => Counter.Fork.form x (read (bundle a) i).1
      (Batch.serial (bundle a) i)) v.handle_eq).trans z)
  exact scatter_off (dest:=fun i => base b + i) (n:=width b)
    (fun i l t => e ⟨i,l.trans_eq v.width_eq,by rwa [v.base_eq] at t⟩)

end Duplicate
end NR15.Flag.Ordered.Pale.Batch
