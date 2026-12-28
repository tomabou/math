import GMP.Reduction.Array.Number

/-! # Checked numbering, forward and inverse tables for both universes -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

abbrev Tables := Numbers × Numbers

def numbered : Cells → Run Tables :=
  together (fun a : Cells => number a.1) (fun a _ => number a.2)

def layout (x : Input) := Cost.bind (flags x) numbered

section Syntax

variable {E F : Type} [Field F] [DecidableEq F]

theorem checkedAdd :
    Checked F (fun z : ℕ × E × Numbers => keep z.2.1 (addID z.1 z.2.2)) := by
  unfold addID
  apply letKeep
  · exact .idx .add (.fst (.snd (.snd .arg))) (.lit .index 1)
  have m : Move F (fun w : (ℕ × E × Numbers) × ℕ => ((w.1.2.1,w.2),w.1.2.2.2)) :=
    .comp (.split (.comp .snd (.split .arg .snd)) .arg) swapLast
  have c : View F (fun w : (ℕ × E × Numbers) × ℕ => w.1.2.2.1) :=
    .fst (.snd (.snd (.fst .arg)))
  have i : View F (fun w : (ℕ × E × Numbers) × ℕ => w.1.1) := .fst (.fst .arg)
  exact Checked.output (dualWrite m c i i c) .assoc

theorem checkedAssign {mask : E → Array ℕ} (h : View F mask) :
    Checked F (fun z : ℕ × E × Numbers =>
      keep z.2.1 (assign (mask z.2.1) z.1 z.2.2)) := by
  unfold assign
  apply branchKeep
  · exact .input (.pair (.comp (.fst (.snd .arg)) h) (.fst .arg)) exprMarked
  · exact checkedAdd
  · exact .value .snd

theorem checkedNumber {mask : E → Array ℕ} (h : View F mask) :
    Checked F (fun z => keep z (number (mask z))) := by
  unfold number
  apply letKeep
  · exact .size h
  have m : Move F (fun z : ((E × ℕ) × Array ℕ) × Array ℕ =>
      (z.1.1, (0,z.1.2,z.2))) :=
    .comp .assoc (.split .arg (.comp (.save .index (.lit .index 0)) .swap))
  have work := checkedLoop (n := fun z : E × ℕ => z.2)
    (body := fun i (z : E × ℕ) => assign (mask z.1) i) (.snd .arg)
    (checkedAssign (.comp (.fst .arg) h))
  have two := Checked.extend (F := F) (n := fun z : (E × ℕ) × Array ℕ => z.1.2)
    .index (.snd (.fst .arg)) (.lit .index 0)
  have one := Checked.extend (F := F) (n := fun z : E × ℕ => z.2)
    .index (.snd .arg) (.lit .index 0)
  exact Checked.pipe one (Checked.pipe two
    (.input m (.output work (.split .fst .arg))))

theorem checkedNumbered : Checked F numbered := by
  have code := checkedTogether (F := F) (p := fun a : Cells => number a.1)
    (q := fun a _ => number a.2) (checkedNumber (.fst .arg))
    (checkedNumber (.snd (.fst .arg)))
  exact Checked.output code .snd

theorem keepPipe {X Y : Type} {p : E → Run X} {q : X → Run Y}
    (hp : Checked F (fun x => keep x (p x))) (hq : Checked F q) :
    Checked F (fun x => keep x (Cost.bind (p x) q)) :=
  Checked.pipe hp (.frame hq)

theorem checkedLayout : Checked F (fun x => keep x (layout x)) :=
  keepPipe (p := flags) (q := numbered) checkedFlags checkedNumbered

end Syntax

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem numbered_spec {bits : Cells}
    (hl : Represents G.retained bits.1) (hv : Represents G.active bits.2) :
    let z := numbered bits
    Indexed G.retained z.1.1 ∧ Indexed G.active z.1.2 ∧
    z.2 ≤ 15+18*m+18*n := by
  exact together_spec (fun a : Cells => number a.1) (fun a _ => number a.2) bits
    (P := Indexed G.retained) (Q := Indexed G.active) (number_spec hl)
    (fun _ => number_spec hv) (by omega)

theorem layout_spec :
    let z := layout (encode G)
    Indexed G.retained z.1.1 ∧ Indexed G.active z.1.2 ∧
    z.2 ≤ 99+65*n+525*m := by
  obtain ⟨hl,hv,w⟩ := flags_spec G
  obtain ⟨l,v,c⟩ := numbered_spec G hl hv
  exact ⟨l,v,(Nat.add_le_add_right (Nat.add_le_add w c) 1).trans (by omega)⟩

end GMP.Reduction.ArrayCode
