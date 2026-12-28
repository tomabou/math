import GMP.Quick.Index

/-! # Updating the predecessor cells with one translation -/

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

abbrev Board := (ℕ × ℕ) × Table × Sparse
abbrev Key := (ℕ × ℕ) × Table
abbrev State := Data × Board

def stamp (k : Key) (i : ℕ) (buf : Sparse) : Run Sparse :=
  Cost.bind (Cost.read k.2 i (0,0,0)) fun v =>
    (Digits.update true).run ((96,k.1.1,k.1.2,0,v.1,i),buf)

theorem stamp_checked : Checked Bit (fun x : ℕ × Key × Sparse =>
    keep x.2.1 (stamp x.2.1 x.1 x.2.2)) := by
  unfold stamp
  apply letKeep
  · certify_cost
  have mv : Move Bit (fun x : (ℕ × Key × Sparse) × Tile =>
      (x.1.2.1,(96,x.1.2.1.1.1,x.1.2.1.1.2,0,x.2.1,x.1.1),x.1.2.2)) := by
    certify_cost
  exact .input mv (.frame (Digits.update true).checked)

def Inscribe (C : ℕ) :=
  ∀ R L i x buf, ((Digits.update true).run ((96,R,L+1,0,x,i),buf)).2 ≤ C*(R+1)

theorem inscribe : ∃ C, Inscribe C := by
  obtain ⟨C,e,h⟩ := Digits.update_price true
  exact ⟨C*(96+1)^e,fun R L i x buf => h _ _ _ _ _ _ _⟩

variable {C : ℕ}

theorem stamp_spec (fee : Inscribe C) (h : Translates L f p)
    (pos : 0 < R) (fits : L+1 ≤ R^96) (lt : i < p.size) (ok : Built p 96 R L i buf) :
    let z := stamp ((R,L+1),p) i buf
    Built p 96 R L (i+1) z.1 ∧ z.2 ≤ C*(R+1)+2 := by
  simp only [stamp,Cost.read,Cost.bind,Digits.update_value]
  refine ⟨ok.next h pos fits lt,?_⟩
  have := fee R L i (start p i) buf
  unfold start tile at this
  omega

end GMP.Tour.Quick
