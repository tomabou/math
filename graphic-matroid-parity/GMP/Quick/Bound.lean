import GMP.Quick.Score
import GMP.Quick.Prepare

/-! # Complete rank preparation from a snapshot -/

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

variable {c C : ℕ}

def setupPrice (C b t Q : ℕ) :=
  effort b t Q + 26 + 3*exponent b +
    (t*Q+1)*(C*(2^exponent b+1)+4)

attribute [local irreducible] gather load

theorem bound (ins : Inscribe C) (read : Rate c)
    (snap : Snapshot G Q bits t rot onTree r D)
    (fit : room n m+1 ≤ (2^exponent bits)^96) :
    let y := prepare.run D
    y.1.1 = D ∧ ReadsRank (room n m) (c+11) (rank y.1) (r t) ∧
      y.2 ≤ setupPrice C bits t Q := by
  let L := room n m
  let R := 2^exponent bits
  have l : 0 < L := by unfold L room; omega
  obtain ⟨chart,lim,toll⟩ := gathered snap.ready l snap.small
  obtain ⟨f,h,eq⟩ := chart
  obtain ⟨good,fee⟩ := load_spec ins h (R := R) (by unfold R; positivity) fit
  have ready := rank_correct (D := D) (R := R) (t := t) read snap.base ⟨f,h,eq⟩
    (snap.ready.bound 0 (Nat.zero_le _)) good
  have spent := fee.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lim) _)
  have init : info D = (room n m,bits,t) := by rw [info,snap.header]
  change (build D).1.1 = D ∧ ReadsRank _ _ (rank (build D).1) _ ∧
    (build D).2 ≤ _
  simp only [build,init,Cost.bind,Reduction.ArrayCode.keep,finish,Cost.div,Cost.add,doubled_eq,ret]
  refine ⟨trivial,ready,?_⟩
  unfold setupPrice exponent
  unfold R exponent at spent
  omega

end GMP.Tour.Quick
