import GMP.Near.Bins.Queue

/-!
# Generating the state queue with its checked scalar program
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def slotFormula : Formula Bit (fun z : (Epoch × Guides) × ℕ => slot z.1.1 z.1.2 z.2) := by
  fixed_formula [pickFormula]

def sizeFormula : Formula Bit (fun z : Epoch × Guides => slots z.1) := by fixed_formula

def fill := table sizeFormula slotFormula (0,0)

def guide := Fixed.both plans runs

def queue := Fixed.pass guide fill

theorem checkedFill : Checked Bit (fun z => keep z (fill z)) :=
  checkedTable sizeFormula slotFormula (0,0)

theorem checkedGuide : Checked Bit (fun z => keep z (guide z)) :=
  checkedBoth checkedPlans checkedRuns

theorem checkedQueue : Checked Bit (fun z => keep z (queue z)) :=
  Fixed.checkedPass checkedGuide checkedFill

def fuel (x : Epoch) := requests x*(parts (file x.1)+1)+heads x+slots x+1

theorem guide_spec : ∃ C, ∀ x, Correct x →
    Guided x (guide x).1 ∧ (guide x).2 ≤ C*fuel x := by
  obtain ⟨A,p⟩ := plans_spec
  obtain ⟨B,r⟩ := runs_spec
  refine ⟨A+B+8,?_⟩
  intro x h
  obtain ⟨a,pa⟩ := p x h
  obtain ⟨b,rb⟩ := r x h
  have planLe := pa.trans (Nat.mul_le_mul_left A
    (show 1+requests x*(parts (file x.1)+1) ≤ fuel x by unfold fuel; omega))
  have runLe := Nat.mul_le_mul_left B (show heads x+1 ≤ fuel x by unfold fuel; omega)
  have slotLe : slots x+1 ≤ fuel x := by unfold fuel; omega
  simp only [guide,Fixed.both,Cost.bind,ret,Nat.add_mul]
  exact ⟨⟨h,a,b⟩,by omega⟩

theorem fill_spec : ∃ C, ∀ x a, Guided x a →
    Queued x (fill (x,a)).1 ∧ (fill (x,a)).2 ≤ C*(slots x+1) := by
  obtain ⟨C,h⟩ := table_spec sizeFormula slotFormula (0,0)
  refine ⟨C,?_⟩
  intro x a ok
  obtain ⟨r,cost⟩ := h (x,a)
  exact ⟨ok.queued r,cost⟩

theorem queue_spec : ∃ C, ∀ x, Correct x →
    Queued x (queue x).1 ∧ (queue x).2 ≤ C*fuel x := by
  obtain ⟨A,guideBound⟩ := guide_spec
  obtain ⟨B,fillBound⟩ := fill_spec
  refine ⟨A+B+1,?_⟩
  intro x h
  obtain ⟨g,cost⟩ := guideBound x h
  obtain ⟨ok,pay⟩ := fillBound _ _ g
  have le : slots x+1 ≤ fuel x := by unfold fuel; omega
  have := pay.trans (Nat.mul_le_mul_left B le)
  simp only [queue,Fixed.pass,Cost.bind,Nat.add_mul,Nat.one_mul]
  exact ⟨ok,by omega⟩

end GMP.Near.Bins
