import FastLDMI.Global.Raw.Machine

/-! # Changing every hidden field preserves the entire timed procedure -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K X Y : Type} [Field K] {t m i : ℕ} {p : Bank m i K}


omit [Field K] in
/-- The proof uses both directions of a simulation at identity on data.
No invariant and no legal-input hypothesis is required here. -/
theorem numerical_eq {E G : Engine t m (Fin i) K X}
    (a : Maps E G id (fun _ => True)) (b : Maps G E id (fun _ => True))
    (c : Entries t m i Y X) : c.program E = c.program G := by
  have run : Entries.run E = Entries.run G := by
    funext x y k
    apply propext
    apply exists_congr
    intro z
    exact and_congr ⟨fun d => (a.digit trivial d).1,fun d => (b.digit trivial d).1⟩ Iff.rfl
  unfold Entries.program Entries.finish
  rw [run]

variable [DecidableEq K]

/-- An arbitrary completion of the proof-only table can include new
matrices, origin and marks. Even the assertion predicate is unconstrained. -/
def replaceFace (p : Bank m i K)
    (f : Page m i K → Face (Fin (width m i)) (Fin i) K)
    (ok : Tree (Fin (width m i)) (Fin m) → Page m i K → Prop) :=
  { machine p with views := { screen m i K with face := f, ok := ok } }

/-- Exact identity of both routines. In particular the dummy entries of
`screen` cannot affect any output or any clock, including on invalid data. -/
theorem invisible (p : Bank m i K)
    (f : Page m i K → Face (Fin (width m i)) (Fin i) K)
    (ok : Tree (Fin (width m i)) (Fin m) → Page m i K → Prop)
    (live : ∀ x, (f x).chart.live = x.mem.active)
    (c : StorageOps m i K (Page m i K)) (h : 0 < m) :
    program c (machine p) h = program c (replaceFace p f ok) h := by
  apply numerical_eq
  · exact ⟨fun z => ⟨z,trivial⟩,fun _ => live _,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩
  · exact ⟨fun z => ⟨z,trivial⟩,fun _ => (live _).symm,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

end
end FastLDMI.Global.Raw
