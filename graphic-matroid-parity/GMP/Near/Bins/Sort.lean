import GMP.Near.Bins.Rows

/-!
# Sorting all occurrences on the four axes
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Shell GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def measured {X Y : Type} (p q : X → Run ℕ) (r : X × ℕ × ℕ → Run Y) (x : X) :=
  Cost.bind (p x) fun n => Cost.bind (q x) fun B => r (x,n,B)

def sorting (t : ℕ) : File → Run (Array ℕ) :=
  measured lengthFormula.run radiusFormula.run (fun z =>
    Radix.sort z.2.1 z.2.2 (fun i => (keyFormula t).run (z.1,i)))

def chart (t : ℕ) := stage (sorting t) (fun z => Cascade.inverse z.2)

def charts := Fixed.both (chart 0) (Fixed.both (chart 1) (Fixed.both (chart 2) (chart 3)))

def prepare := Fixed.both offsets charts

theorem checkedMeasures {X Y : Type} {p q : X → Run ℕ} {r : X × ℕ × ℕ → Run Y}
    (a : Expr Bit p) (b : Expr Bit q)
    (h : Checked Bit (fun z : X × ℕ × ℕ => keep z.1 (r z))) :
    Checked Bit (fun x => keep x (measured p q r x)) := by
  unfold measured
  apply letKeep a
  apply letKeep (.input (.fst .arg) b)
  exact .input .assoc h

theorem checkedSortBy {f : File → Generator Radix.Key} (hf : Reads Bit f) :
    Checked Bit (fun s => keep s (measured lengthFormula.run radiusFormula.run
      (fun z => Radix.sort z.2.1 z.2.2 (f z.1)) s)) :=
  checkedMeasures (r := fun z : File × ℕ × ℕ => Radix.sort z.2.1 z.2.2 (f z.1))
    lengthFormula.check radiusFormula.check (Virtual.checkedSorted hf)

theorem checkedSorting (t : ℕ) : Checked Bit (fun s => keep s (sorting t s)) :=
  checkedSortBy (f := fun s i => (keyFormula t).run (s,i)) (keyFormula t).check

theorem checkedChart (t : ℕ) : Checked Bit (fun s => keep s (chart t s)) :=
  checkedStage (checkedSorting t) (checkedRight Cascade.checkedInverse)

theorem checkedCharts : Checked Bit (fun s => keep s (charts s)) :=
  checkedBoth (checkedChart 0)
    (checkedBoth (checkedChart 1) (checkedBoth (checkedChart 2) (checkedChart 3)))

theorem checkedPrepare : Checked Bit (fun s => keep s (prepare s)) :=
  checkedBoth checkedOffsets checkedCharts

theorem sorting_spec (t : ℕ) (ht : t < 4) : ∃ C, ∀ s, Good s →
    let z := sorting t s
    Radix.Sorted (entries s) (fun i => key t (s,i)) z.1 ∧ z.2 ≤ C*(size s+1) := by
  obtain ⟨L,len⟩ := lengthFormula.bounded
  obtain ⟨R,rad⟩ := radiusFormula.bounded
  obtain ⟨K,keys⟩ := (keyFormula t).bounded
  let C := L+R+8*K+119
  refine ⟨C,?_⟩
  intro s hs
  have := len s
  have := rad s
  obtain ⟨ok,tm⟩ := Radix.sort_spec (n := entries s) (key := fun i => key t (s,i))
    (f := fun i => (keyFormula t).run (s,i))
    (fun i hi => hs.keys ht hi) (fun i _ => ⟨(keyFormula t).value _,keys _⟩)
  simp only [sorting,measured,Cost.bind,lengthFormula.value,radiusFormula.value]
  refine ⟨ok,?_⟩
  have a : entries s*(8*K+119) ≤ C*entries s := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have b := Nat.mul_le_mul_right (radius s) (show 44 ≤ C by unfold C; omega)
  have base : L+R+69 ≤ C := by unfold C; omega
  rw [show size s = entries s+radius s by unfold size radius; omega,
    Nat.mul_succ,Nat.mul_add]
  omega

theorem chart_of_sorted {s : File} {t C : ℕ} (p : File → Run (Array ℕ))
    (h : Radix.Sorted (entries s) (fun i => key t (s,i)) (p s).1 ∧ (p s).2 ≤ C*(size s+1)) :
    let y := stage p (fun v => Cascade.inverse v.2) s
    Ranked s t y.1 ∧ y.2 ≤ (C+14)*(size s+1) := by
  obtain ⟨ok,tm⟩ := h
  obtain ⟨inv,cost⟩ := Cascade.inverse_spec ok.toPermutation
  simp only [stage,Cost.bind,keep]
  refine ⟨⟨ok,inv⟩,?_⟩
  have : entries s ≤ size s := by unfold size; omega
  rw [Nat.add_mul]
  omega

theorem chart_spec (t : ℕ) (ht : t < 4) : ∃ C, ∀ s, Good s →
    Ranked s t (chart t s).1 ∧ (chart t s).2 ≤ C*(size s+1) := by
  obtain ⟨C,h⟩ := sorting_spec t ht
  exact ⟨C+14,fun s hs => chart_of_sorted (sorting t) (h s hs)⟩

def Linear {Y : Type} (p : File → Run Y) (P : File → Y → Prop) :=
  ∃ C, ∀ s, Good s → P s (p s).1 ∧ (p s).2 ≤ C*(size s+1)

theorem pair_linear {Y Z : Type} {p : File → Run Y} {q : File → Run Z}
    {P : File → Y → Prop} {Q : File → Z → Prop} (a : Linear p P) (b : Linear q Q) :
    Linear (Fixed.both p q) (fun s y => P s y.1 ∧ Q s y.2) := by
  obtain ⟨A,a⟩ := a
  obtain ⟨B,b⟩ := b
  refine ⟨A+B+2,?_⟩
  intro s hs
  obtain ⟨p,pay⟩ := a s hs
  obtain ⟨q,cost⟩ := b s hs
  simp only [Fixed.both,Cost.bind,ret,Nat.add_mul]
  exact ⟨⟨p,q⟩,by omega⟩

theorem chart_linear (t : ℕ) (ht : t < 4) : Linear (chart t) (fun s => Ranked s t) :=
  chart_spec t ht

theorem charts_spec : Linear charts All := by
  obtain ⟨C,h⟩ := pair_linear (chart_linear 0 (by decide))
    (pair_linear (chart_linear 1 (by decide))
      (pair_linear (chart_linear 2 (by decide)) (chart_linear 3 (by decide))))
  refine ⟨C,?_⟩
  intro s hs
  obtain ⟨⟨a,b,c,d⟩,cost⟩ := h s hs
  refine ⟨?_,cost⟩
  intro t ht
  interval_cases t
  · exact a
  · exact b
  · exact c
  exact d

abbrev Prepared := Array ℕ × Axes

def Ready (s : File) (a : Prepared) :=
  Index (entries s) (owners s) (owner s) a.1 ∧ All s a.2

theorem prepare_spec : Linear prepare Ready :=
  pair_linear (p := offsets) (P := fun s => Index (entries s) (owners s) (owner s))
    offsets_spec charts_spec

end GMP.Near.Bins
