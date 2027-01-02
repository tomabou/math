import NR15.Tier.ThinTiles
import NR15.Tier.Action
/-! The sparse application reads only the active palette entries
of the test matrix. This prevents a white-by-white intermediate
when the long external side is used with black arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Thin
open NR53 NR15.Tier.Stream NR15.Tier.Deal NR15.Tier.Trim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R H D n : ℕ} {θ δ : ℝ}


abbrev Apply (F : Type) := (ℕ × ℕ) × (Hand F × Saved F) × Ids × Grid F
abbrev scale (a : Apply F) := a.1.1
abbrev count (a : Apply F) := a.1.2
abbrev hand (a : Apply F) := a.2.1.1
abbrev done (a : Apply F) := a.2.1.2
abbrev indices (a : Apply F) := a.2.2.1
abbrev grid (a : Apply F) := a.2.2.2
abbrev list (a : Apply F) := palette (done a)
abbrev middle (a : Apply F) := (list a).1.1
def probe (a : Apply F) : Grid F :=
  fun i j => grid a i (axisAt (hand a) (j-1))
def plan (a : Apply F) : Spread F :=
  (indices a,query (hand a) (done a),list a)
def run (a : Apply F) := Trim.run (probe a) (count a) (plan a)

theorem entry {a : Apply F}
    (c : Compact (hand a) (done a) n) {i j : ℕ}
    (p : i < count a) (u : j < (indices a).1) (e : (indices a).2 j < n) :
    run a i j = ∑ k : Axis (hand a),
      grid a i (axisAt (hand a) (number (hand a) k).val) *
      query (hand a) (done a) ((indices a).2 j) (spot (hand a) k) := by
  have v := Shape.run_eq c (probe a) p (J:=indices a) u e
  simp only [probe,spot,Nat.add_sub_cancel] at v
  exact v

section
variable (x : I → Apply F) {T : I → ℝ} (z : Budget T)
    (e : Area (fun i => count (x i)) (fun i => plan (x i)) T)
include z e

theorem left : Paid F x
    (fun i => mainLeft (probe (x i)) (count (x i)) (list (x i)).1) T := by
  have m : Paid F x (fun i => lastSlot (list (x i)).1) T :=
    paid_scan (show Fixed F (middle (F:=F)) by circuit) (Fixed.num 0).empty
      (show Fixed F (fun z : (Apply F × ℕ) × Mem ℕ =>
        store z.2 ((list z.1.1).1.2 z.1.2) (z.1.2+1)) by circuit) _ z e.mid
  apply (Paid.input.pair m).seq
  exact Fixed.payRect (show Fixed F (fun z : Apply F × Mem ℕ => count z.1) by circuit)
    (show Fixed F (fun z : Apply F × Mem ℕ => middle z.1) by circuit)
    (show Fixed F (fun z : (((Apply F × Mem ℕ) × ℕ) × ℕ) =>
      let k := (list z.1.1.1).1.2 z.2
      if z.1.1.2 k = z.2+1 then probe z.1.1.1 z.1.2 k else 0) by circuit)
    _ z (fun i => ⟨e.rows i,e.mid i,e.left i⟩)

theorem right : Paid F x (fun i => mainRight (plan (x i))) T :=
  Fixed.payRect (show Fixed F (middle (F:=F)) by circuit)
    (show Fixed F (fun z : Apply F => (indices z).1) by circuit)
    (show Fixed F (fun z : (Apply F × ℕ) × ℕ => centerRight
      (query (hand z.1.1) (done z.1.1)) (list z.1.1).1 (indices z.1.1) z.1.2 z.2) by circuit)
    _ z (fun i => ⟨e.mid i,e.cols i,e.right i⟩)

theorem assemble (H : I → Grid F) : Paid F (fun i => (x i,H i))
    (fun i => assembled (probe (x i)) (H i) (count (x i)) (plan (x i))) T :=
  Fixed.payRect (show Fixed F (fun z : Apply F × Grid F => count z.1) by circuit)
    (show Fixed F (fun z : Apply F × Grid F => (indices z.1).1) by circuit)
    (show Fixed F (fun z : ((Apply F × Grid F) × ℕ) × ℕ =>
      let a := z.1.1.1
      let i := (indices a).2 z.2
      let g := probe a
      let u := query (hand a) (done a)
      z.1.1.2 z.1.2 z.2 + piece g u z.1.2 i ((list a).2.1 i) +
        piece g u z.1.2 i ((list a).2.2 i)) by circuit)
    _ z (fun i => ⟨e.rows i,e.cols i,e.dst i⟩)

end
end NR15.Tier.Thin

