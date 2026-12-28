import GMP.Panels.Decoder.First
import GMP.Panels.Decoder.Sequence

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


namespace Odd

open GMP.Tour.Order

abbrev Names := (ℕ × ℕ) × Array ℕ

def name (q : Names) (i : ℕ) := Cost.read q.2 i 0

def rank (q : Names) := keep q (indices (name q) q.1.1 q.1.2)

theorem rank_checked : Checked Bit rank :=
  checkedIndices (F:=Bit) (key:=name) (by unfold ReadDigit; certify_cost)
    (.fst (.fst .arg)) (.snd (.fst .arg))

def pair (q : ℕ × Array ℕ) :=
  Cost.bind (Cost.size q.2) fun n =>
  Cost.bind (rank ((n,q.1),q.2)) fun z =>
  Cost.bind (scan ((z.1.1.1,0),z.2,z.1.2)) fun r =>
  let t := frame scan (r.2,(r.1.1.1,r.2),r.1.2)
  ((t.1.1,t.1.2.2),t.2)

theorem pair_checked : Checked Bit pair := by
  certify_cost [rank_checked,scan_checked]

variable {names : Array ℕ} {key : Fin p → ℕ} {bits : ℕ}

theorem arrange (data : Encodes names key) (lt : ∀ i, key i < 2^bits) :
    let z := rank ((p,bits),names)
    (∃ π : Equiv.Perm (Fin p), Encodes z.1.2 (Fin.val ∘ π) ∧ Monotone (key ∘ π)) ∧
      z.2 ≤ 6+7*p+bits*(42+p*36) := by
  let d := name ((p,bits),names)
  have read (i : Fin p) : (d i.val).1 = key i := by simp [d,name,Cost.read,data.2 i]
  have fits (i) (h : i < p) : (d i).1 < 2^bits := (read ⟨i,h⟩).symm ▸ lt ⟨i,h⟩
  obtain ⟨out,tm⟩ := indices_spec (c:=1) (fun _ _ => le_rfl) fits
  obtain ⟨π,ord,inc⟩ := permutation out
  refine ⟨⟨π,ord,?_⟩,tm⟩
  intro i j le
  simpa only [read,Function.comp_apply] using inc le

def TopTwo (key : Fin p → ℕ) (q : ℕ × ℕ) :=
  Ready (parity key) 0 q.1 ∧ Ready (parity key) q.1 q.2

theorem pair_spec (data : Encodes names key) (lt : ∀ i, key i < 2^bits) :
    let z := pair (bits,names)
    TopTwo key z.1 ∧ z.2 ≤ 12+37*p+bits*(42+p*36) := by
  obtain ⟨⟨π,ord,sorted⟩,tm⟩ := arrange data lt
  obtain ⟨back,l,u⟩ := scan_spec ord data sorted 0
  obtain ⟨_,r,v⟩ := scan_spec ord data sorted
    (scan ((p,0),(rank ((p,bits),names)).1.2,names)).1.2
  have same : (rank ((p,bits),names)).1.1 = ((p,bits),names) := rfl
  simp only [pair,Cost.bind,Cost.size,data.1,frame,same,back]
  exact ⟨⟨l,r⟩,by omega⟩

end Odd

end GMP.Panels.Decoder

