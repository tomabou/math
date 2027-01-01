import FastLDMI.Blocking.Pipe.Tier.LitePageLoad

/-! # Direct write loop for partially occupied pages -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X]


/-- Frames pass the address, two handles and the support bit. Each iteration
reads a list cell and reserves four scalar fetches, three tests and three
stores (address, data, support), including for an unoccupied slot. -/
def slotTime :=
  callWith 4 + readNode 2 + 4*fetch1 + 3*test1 + 3*store1 + pass1 + produce 4

/-- The empty page is the null sparse array. Only valid tile offsets can be
read from a page. Form the support bit during the same pass as the stores. -/
def fill (x : I → K) : ℕ → List I → Result (Page I K)
  | 0, _ => ⟨⟨fun _ => 0,false⟩,slotTime⟩
  | m+1, [] =>
    let a := fill x m []
    ⟨a.value,a.cost + slotTime⟩
  | m+1, i::l =>
    let a := fill x m l
    let v := x i
    ⟨⟨Function.update a.value.data i v, decide (v ≠ 0) || a.value.lit⟩,
      a.cost + slotTime⟩

omit [Fintype I] in
theorem fill_value (x : I → K) (n : ℕ) (l : List I) (h : l.length ≤ n) :
    (fill x n l).value = (Page.load l x).value := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := by simpa using h
    simp [e,fill,Page.load,light]
  | succ n ih =>
    cases l with
    | nil => exact ih [] (by simp)
    | cons i l =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      simp only [fill,ih _ h,Page.load,light,List.any_cons]
      congr 1
      funext j
      by_cases m : j = i
      · subst j
        simp
      · simp [m]

omit [Fintype I] in
theorem fill_cost (x : I → K) (n : ℕ) (l : List I) :
    (fill x n l).cost = 32*(n+1) := by
  have k : slotTime = 32 := by rfl
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l <;> simp only [fill,ih,k] <;> omega

/-- All page contents and the clock of the packed-row allocator. -/
theorem load_paid (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :
    (MM.tabulate (MM.Bound.given s.levels) fun j =>
      fill x s.width (entries o (s.tile j.val))) = Row.loadPages o s x := by
  unfold Row.loadPages
  congr 1
  funext j
  have h : (entries o (s.tile j.val)).length ≤ s.width := by
    rw [entries_length]
    exact s.small _
  rw [← fill_value _ _ _ h,← fill_cost x s.width (entries o (s.tile j.val))]

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
