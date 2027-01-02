import NR15.Flag.BrineJob
import NR15.Flag.PaleSlipRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open NR15.Flag.Numerical NR15.Root.DNS Bundle Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {k l n m i j : ℕ} {P : Mem ℕ} {a b : ArrayIn F}


/-- Equal entries needed to compare a single pair, without its raw row numbers. -/
structure Triplet (P : Mem ℕ) (a b : ArrayIn F) (i : ℕ) : Prop where
  first : left b.1 i = P (left a.1 i)
  next : right b.1 i = P (right a.1 i)
  tag : token b.1 i = token a.1 i
  pay : prices b.1 i = prices a.1 i
  firstTrial : trialRow b.1 i (left b.1 i) = trialRow a.1 i (left a.1 i)
  nextTrial : trialRow b.1 i (right b.1 i) = trialRow a.1 i (right a.1 i)
  firstTable : b.2.2.1 (left b.1 i) = a.2.2.1 (left a.1 i)
  nextTable : b.2.2.1 (right b.1 i) = a.2.2.1 (right a.1 i)

structure Imitated (P : Mem ℕ) (a b : ArrayIn F) : Prop where
  handle : b.2.1 = a.2.1
  base : b.2.2.2.1 = a.2.2.2.1
  amount : b.1.2.2.1 = a.1.2.2.1
  seat : low b.1 = low a.1
  fee : wage b.1 (firstDepth b.1) (head b.1) = wage a.1 (firstDepth a.1) (head a.1)
  probes : ∀ j < total a.1, query b.1 j (head b.1) = query a.1 j (head a.1)
  items : ∀ i < a.1.2.2.1, Triplet P a b i

namespace Imitated
variable (v : Imitated P a b)
include v
theorem same_value (h : j < total a.1) (k : ℕ) :
    value (align b,j) k = value (align a,j) k := by
  have u := v.items (j/3) (by unfold total at h;omega)
  have y := u.pay
  simp only [prices,Prod.mk.injEq] at y
  have e : pairPrice b.1 j = pairPrice a.1 j ∧
      b.2.2.1 (side b.1 j) = a.2.2.1 (side a.1 j) := by
    by_cases c : j % 3 = 1
    · simp only [pairPrice,side,c,ite_true]
      exact ⟨y.2.1,u.firstTable⟩
    simp only [pairPrice,side,c,ite_false]
    exact ⟨y.2.2,u.nextTable⟩
  simp only [value,pos,dest,refAt,align,e.1,e.2,v.seat,y.1,v.handle]
  rfl

theorem same_filtered (h : j < total a.1) :
    filtered (align b,j) = filtered (align a,j) := by
  rw [filtered,funext (v.same_value h)]
  simp only [filtered,align,v.handle]
  rfl

theorem same_response (h : j < total a.1) :
    response (project b) j = response (project a) j := by
  have s : j < total b.1 := by rw [total,v.amount]; exact h
  simp only [response,project,v.probes j h,contacts,tab_in _ _ s,tab_in _ _ h,v.same_filtered h,
    show (align b).1 = b from rfl,show (align a).1 = a from rfl,v.handle]

end Imitated
end NR15.Flag.Ordered.Pale.Slip
