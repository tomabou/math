import GMP.Near.Tiny.Matrix
import GMP.Near.Tiny.Start

/-!
# Compressed cut matrix

The cut numbering is shared between all four axes. On an axis
different from the specified axis its inert value is zero.
Missing slots may also introduce redundant comparisons.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Plan := Shape × Short.Search × Bins.Cuts
abbrev Slots := Plan × ℕ

def threshold (x : Slots) (t j : ℕ) :=
  let c := Bins.cut x.1.2.2 x.2 (j-1)
  if t = c.1 then c.2 else 0

def ordinal (k : ℕ) (x : Slots) (t j : ℕ) :=
  if j = 0 then 0 else Short.answer k (x.1.2.1,x.2,t,threshold x t j)

def ordinalFormula (k : ℕ) :
    Formula Bit (fun z : Slots × ℕ × ℕ => ordinal k z.1 z.2.1 z.2.2) := by
  let lim : Formula Bit (fun z : Slots × ℕ × ℕ => threshold z.1 z.2.1 z.2.2) :=
    by fixed_formula
  let seek := lim.save (Formula.focus (h := fun z : (Slots × ℕ × ℕ) × ℕ =>
    (z.1.1.1.2.1,z.1.1.2,z.1.2.1,z.2)) (by certify_cost) (Short.answerFormula k))
  exact seek.save (e := fun z => if z.1.2.2 = 0 then 0 else z.2) (by fixed_formula)

def cutDigit (k : ℕ) (x : Slots) (i : ℕ) := ordinal k x (i%4) (i/4+1)
def span (x : Slots) := x.1.1.2*4

def cutWord (k : ℕ) (x : Slots) :=
  Micro.encode (radix x.1.1) (cutDigit k x) (span x)

def cutDigitFormula (k : ℕ) :
    Formula Bit (fun z : Slots × ℕ => cutDigit k z.1 z.2) := by
  let index : Formula Bit (fun z : Slots × ℕ => (z.2%4,z.2/4+1)) := by fixed_formula
  exact index.save (Formula.focus (h := fun z : (Slots × ℕ) × ℕ × ℕ =>
    (z.1.1,z.2)) (by certify_cost) (ordinalFormula k))

def cutScan (k : ℕ) : Scan span (cutWord k) := by
  unfold cutWord
  exact Scan.word (X := Slots) (p := fun x => radix x.1.1) (v := cutDigit k) (n := span)
    (by fixed_formula) (by fixed_formula) (cutDigitFormula k)

structure Compressed (k : ℕ) (x : Slots) (v : ℕ) : Prop where
  width : v < bounds x.1.1
  value : ∀ t < 4, ∀ j < unitSize x.1.1, slot x.1.1 v t j = ordinal k x t j

structure Known (k : ℕ) (y : Bins.Feed) (z : Bins.Depot) (x : Slots) : Prop where
  indexed : ∃ s, Short.Indexed s k x.1.1.1 y z x.1.2.1
  owner : x.2 < Bins.owners (Bins.file z)

variable {k : ℕ} {x : Slots} {y : Bins.Feed} {z : Bins.Depot}

theorem Known.chart (h : Known k y z x) :
    Short.Charted y z x.1.2.1.1.2 x.1.1.1 := h.indexed.choose_spec.chart

theorem ordinal_lt (h : Known k y z x) {t : ℕ} (ht : t < 4) (j : ℕ) :
    ordinal k x t j < radix x.1.1 := by
  unfold ordinal
  split
  · exact pos _
  obtain ⟨_,s⟩ := h.indexed
  exact ((s.seek h.owner ht _).le.trans (h.chart.bound h.owner)).trans_lt
    (by unfold radix; omega)

theorem cutWord_spec (h : Known k y z x) : Compressed k x (cutWord k x) := by
  have fit : ∀ i < span x, cutDigit k x i < radix x.1.1 :=
    fun i _ => ordinal_lt h (show i%4 < 4 by omega) _
  refine ⟨encode_lt (pos _) fit,?_⟩
  intro t ht j hj
  by_cases eq : j = 0
  · simp [slot,ordinal,eq]
  rw [slot,ite_eq_right eq,cutWord,field_encode (pos _) fit (by unfold unitSize at hj; unfold span; omega)]
  rw [cutDigit,show ((j-1)*4+t)%4 = t by omega,show ((j-1)*4+t)/4+1 = j by omega]

end GMP.Near.Tiny
