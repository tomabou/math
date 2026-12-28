import GMP.Near.Fixed.Tables

/-!
# Composing procedures that retain their input

A stage receives the current environment together with a fresh
result. The retained and discarded cases use only ownership moves.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

variable {F W X Y Z : Type} [Field F] [DecidableEq F]
   {p : X → Run Y} {q : X × Y → Run Z}

def stage (p : X → Run Y) (q : X × Y → Run Z) (x : X) : Run (Y × Z) :=
  Cost.bind (p x) fun y => keep y (q (x,y))

def pass (p : X → Run Y) (q : X × Y → Run Z) (x : X) : Run Z :=
  Cost.bind (p x) fun y => q (x,y)

theorem checkedStage (h : Checked F (fun x => keep x (p x)))
    (k : Checked F (fun y => keep y (q y))) :
    Checked F (fun x => keep x (stage p q x)) :=
  .output (.pipe h k) .assoc

theorem checkedPass (h : Checked F (fun x => keep x (p x)))
    (k : Checked F (fun y => keep y (q y))) :
    Checked F (fun x => keep x (pass p q x)) :=
  .output (.pipe h k) (.split .fst .arg)

theorem checkedRight (h : Checked F (fun x => keep x (p x))) :
    Checked F (fun z : W × X => keep z (p z.2)) :=
  .output (.frame h) .unassoc

theorem checkedLeft (h : Checked F (fun x => keep x (p x))) :
    Checked F (fun z : X × W => keep z (p z.1)) :=
  .output (.input .swap (checkedRight h)) (.split .swap .arg)

theorem checkedFocus {T : Type} {v : W → T × X} {w : T × X → W}
    (a : Move F v) (b : Move F w) (eq : ∀ z, w (v z) = z)
    (h : Checked F (fun x => keep x (p x))) :
    Checked F (fun z => keep z (p (v z).2)) := by
  have r := Checked.output (.input a (checkedRight h)) (.split b .arg)
  simp only [keep,eq] at r
  exact r

theorem checkedTrim {w : Y → Z} (h : Checked F (fun x => keep x (p x)))
    (out : Move F w) : Checked F (fun x => keep x (w (p x).1,(p x).2)) :=
  .output h (.split .arg out)

theorem checkedCompute {f : X → Y} (n : Formula F f)
    (k : Checked F (fun y => keep y (q y))) :
    Checked F (fun x => keep x (pass n.run q x)) :=
  letKeep n.check (.output k (.split .fst .arg))

theorem stage_spec {P : X → Y → Prop} {Q : X × Y → Z → Prop}
    {c d : ℕ} {x : X}
    (a : P x (p x).1 ∧ (p x).2 ≤ c)
    (b : ∀ y, P x y → Q (x,y) (q (x,y)).1 ∧ (q (x,y)).2 ≤ d) :
    let z := stage p q x
    P x z.1.1 ∧ Q (x,z.1.1) z.1.2 ∧ z.2 ≤ c+d+1 := by
  obtain ⟨done,cost⟩ := b _ a.1
  exact ⟨a.1,done,Nat.add_le_add_right (Nat.add_le_add a.2 cost) _⟩

end GMP.Near.Fixed
