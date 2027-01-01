import FastLDMI.Audit.Signed.Session

/-!
# Scalar additions used to materialize the frozen table

At any recursive return in `Emit.taxes`, the table still being
accumulated is a suffix of the initial cut list. This proof even covers
arbitrary sublists. A threshold only removes nonnegative summands.
-/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking.Emit Blocking.Regions

variable {X : Type} [DecidableEq X]

theorem tax_part (x : X) (k : ℕ) {s t : CutList X} (p : s.Sublist t) :
    0 ≤ (taxes x k (s.map tagged)).value ∧ (taxes x k (s.map tagged)).value ≤ charge t x := by
  rw [(taxes_spec x k s).1,charge]
  induction p with
  | slnil => simp
  | cons u _ ih =>
    rw [List.map_cons,List.sum_cons]
    split <;> omega
  | cons₂ u _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    split_ifs <;> grind

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {F : Frozen T I R K} {d : ℕ} {M : Mat (Axes T I) K}

theorem tax (g : F.Valid M d) (x : V T I R) (k : ℕ) {s : CutList (V T I R)}
    (p : s.Sublist F.cuts) :
    0 ≤ (taxes x k (s.map tagged)).value ∧ (taxes x k (s.map tagged)).value ≤ d :=
  ⟨(tax_part x k p).1,(tax_part x k p).2.trans (valid_mass g x).2⟩

theorem chosen_time (g : F.Valid M d) (x : V T I R) (z : Stamp (V T I R)) :
    0 ≤ (localTime d (F.cuts.map tagged) z x).value ∧
      (localTime d (F.cuts.map tagged) z x).value ≤ d := by
  have h := tax g x z.count (List.Sublist.refl F.cuts)
  simp only [localTime]
  omega

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Fintype T] [Fintype I] [Fintype R] in
theorem adjust_range (x : V T I R) (p : ℤ) :
    |(adjust x p).value| ≤ |p|+2 := by
  rcases x with _|(_|(_|_)) <;> simp only [adjust] <;>
    exact abs_le.mpr (by have := abs_le.mp (le_refl |p|);constructor <;> omega)

theorem emitted (g : F.Valid M d) (p : Box F.p (2*(d:ℤ)+1)) (x : V T I R) :
    let l := (d:ℤ) - (taxes x 0 (F.cuts.map tagged)).value
    0 ≤ l ∧ l ≤ d ∧ |F.p x + l| ≤ 3*(d:ℤ)+1 ∧
      |(baseRun d F.p (F.cuts.map tagged) x).value| ≤ 3*(d:ℤ)+3 := by
  have t := tax g x 0 (List.Sublist.refl F.cuts)
  have y := abs_le.mp (p x)
  have k := adjust_range x (F.p x + ((d:ℤ) - (taxes x 0 (F.cuts.map tagged)).value))
  have b : |F.p x + ((d:ℤ) - (taxes x 0 (F.cuts.map tagged)).value)| ≤ 3*(d:ℤ)+1 :=
    abs_le.mpr (by constructor <;> omega)
  simp only [baseRun]
  exact ⟨by omega,by omega,b,by omega⟩

end FastLDMI.Audit.Signed
