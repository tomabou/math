import FastLDMI.Pulse.Left
import Mathlib.Data.List.FinRange

/-! # Numbering a scan by consecutive scalar indices

A tagged range uses consecutive, disjoint intervals. An element is a
scalar offset in their concatenation. Injection into the right interval
adds the stored left width. The list appearing in the semantics of a
loop is used only to prove which indices its counter visits. -/

open LDMI
namespace FastLDMI.Cursor
open MM (Result)
variable {I J A B : Type} {n i : ℕ}

def width : {I : Type} → Axis I → ℕ
  | _,.fin n _ => n
  | _,.sum a b => width a + width b

def number : {I : Type} → Axis I → I → ℕ
  | _,.fin _ _,x => x.val
  | _,.sum a _,.inl x => number a x
  | _,.sum a b,.inr y => width a + number b y

theorem width_len (a : Axis I) : width a = a.len := by
  induction a with
  | fin => simp [Axis.len,Axis.indices,width]
  | sum a b ha hb =>
    simp only [width,ha,hb,Axis.len,Axis.indices,List.length_append,List.length_map]

theorem number_lt (a : Axis I) (x : I) : number a x < width a := by
  induction a with
  | fin => exact x.isLt
  | sum a b ha hb =>
    cases x with
    | inl x => exact (ha x).trans_le (Nat.le_add_right _ _)
    | inr y => exact Nat.add_lt_add_left (hb y) _

theorem inj (a : Axis I) : Function.Injective (number a) := by
  induction a with
  | fin => exact fun _ _ h => Fin.ext h
  | sum a b ha hb =>
    rintro (r|r) (s|s) h
    · exact congrArg Sum.inl (ha h)
    · have := number_lt a r
      simp only [number] at h
      omega
    · have := number_lt a s
      simp only [number] at h
      omega
    · exact congrArg Sum.inr (hb (Nat.add_left_cancel h))

theorem counter (a : Axis I) : a.indices.map (number a) = List.range' 0 (width a) := by
  induction a with
  | fin n e =>
    change (List.finRange n).map Fin.val = List.range' 0 n
    rw [List.map_coe_finRange_eq_range,List.range_eq_range']
  | sum a b ha hb =>
    rw [Axis.indices,List.map_append,List.map_map,List.map_map]
    change a.indices.map (number a) ++ b.indices.map ((width a + ·) ∘ number b) = _
    rw [← List.map_map,ha,hb,List.map_add_range',Nat.add_zero,width]
    simpa only [Nat.zero_add] using
      (List.range'_append_1 (s:=0) (m:=width a) (n:=width b))

theorem position (a : Axis I) {i : ℕ} (hi : i < a.len) :
    number a (a.indices.get ⟨i,hi⟩) = i := by
  have h : i < (a.indices.map (number a)).length := by
    rw [List.length_map]
    exact hi
  have e := congrArg (fun l : List ℕ => l[i]?) (counter a)
  dsimp only at e
  rw [List.getElem?_eq_getElem h] at e
  have h' : i < (List.range' 0 (width a)).length := by rwa [← counter]
  rw [List.getElem?_eq_getElem h',List.getElem_map,List.getElem_range'] at e
  simpa using e

theorem legal (a : Axis I) {i : ℕ} (hi : i < width a) : ∃! x, number a x = i := by
  rw [width_len] at hi
  exact ⟨_,position a hi,fun y h => inj a (h.trans (position a hi).symm)⟩

theorem left (a : Axis I) (b : Axis J) (x : I) :
    number (a.sum b) (.inl x) < width a := number_lt a _

theorem right (a : Axis I) (b : Axis J) (y : J) :
    width a ≤ number (a.sum b) (.inr y) ∧
       number (a.sum b) (.inr y) - width a = number b y := by
  simp only [number,Nat.le_add_right,Nat.add_sub_cancel_left,and_self]

end FastLDMI.Cursor
