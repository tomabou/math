import GMP.Quick.Load

/-! # Preserving the live predecessor table on a read -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}


def pick (R N y : ℕ) (buf : Sparse) : Run ℕ :=
  let u := (Digits.read true).run (buf,96,R,N,0,y)
  (u.1.2,u.2)

attribute [local irreducible] Digits.read

theorem pick_eq (R L x : ℕ) (buf : Sparse) :
    (pick R (L+1) (x+1) buf).1 = pred 96 R L buf x := by
  simp only [pick,Digits.read_value,pred]

theorem pick_price : ∃ c, ∀ R N x buf, (pick R N x buf).2 ≤ c := by
  obtain ⟨C,e,bound⟩ := Digits.read_price true
  exact ⟨C*(96+1)^e,fun R N x buf => bound buf 96 R N 0 x⟩


theorem pick_checked {R N y : E → ℕ} (a : View Bit R) (b : View Bit N) (c : View Bit y) :
    Checked Bit (fun z : E × Sparse => keep z (pick (R z.1) (N z.1) (y z.1) z.2)) := by
  have mv : Move Bit (fun z : E × Sparse =>
      (z.1,z.2,96,R z.1,N z.1,0,y z.1)) :=
    .comp (.save (.pair .index (.pair .index (.pair .index (.pair .index .index))))
      (.comp (.fst .arg) (.pair (.lit .index 96) (.pair a (.pair b (.pair (.lit .index 0) c))))))
      .assoc
  have run := Checked.input mv (Checked.frame (Digits.read true).checked)
  have restore := Checked.output run (.unassoc)
  convert restore using 1
  funext z
  simp only [Cost.frame,pick,Reduction.ArrayCode.keep,Digits.read_value]

end GMP.Tour.Quick
