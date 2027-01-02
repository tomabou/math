import NR15.Flag.PaleSorted

/-! Paid schedule reconstruction from a compressed slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Tier.Fold NR15.Run
namespace Pale
variable [DecidableEq F] {a : Fold.Slot x} {b₀ : Level.Sound N x}
  {w : Cabinet F × Fold.Lists} {I : Ids}

namespace Layout
variable (h₀ : w.1 = Uncut.thin x) (u : Fold.Listed b₀ a w.2)
  (r l : Fin (result w).1)

abbrev Tray (F : Type) := Cabinet F × Fold.Lists

theorem eligible : Fixed F (fun z : Tray F × ℕ => eligibleAt z.1 z.2) := by
  have j : Fixed F (fun z : Tray F × ℕ => columnAt z.1 z.2) := by circuit
  have k : Fixed F (fun z : Tray F × ℕ => exitAt z.1.2 (columnAt z.1 z.2)) := by circuit
  exact (Level.fixed_label Fixed.var.fst.fst j k).eq j

theorem paid {ι : Type*} {z : ι → Tray F} :
    Paid F z (result ∘ z) (fun i => Merge.price (fringe (z i).2).1) := by
  let T := fun i => Merge.price (fringe (z i).2).1
  have t : Budget T := fun _ => Merge.floor _
  have v : ∀ i, ((keep (z i)).1:ℝ) ≤ T i := fun i =>
    (Nat.cast_le.mpr (size _)).trans (Merge.base _)
  have y : Paid F z (keep ∘ z) T :=
    Fixed.enumerate (show Fixed F (fun r : Tray F => (fringe r.2).1) by circuit)
      eligible _ t (fun _ => Merge.base _)
  have c : Fixed F (fun r : (Tray F × Ids) × ℕ => exitKey r.1.1 r.1.2 r.2) :=
    Fixed.asInt (by circuit)
  have s : Paid F z (source ∘ z) T := y.pair ((Paid.input.pair y).seq
    (Fixed.var.snd.fst.payTab (Fixed.int 0) c _ t v))
  have a : Paid F z (fun i => (Merge.output (source (z i))).1) T := by
    refine s.seq (Merge.paid_output.fst.mono ?_)
    intro i
    have e := size (z i)
    change Merge.price (keep (z i)).1 ≤ Merge.price _
    unfold Merge.price
    exact mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_right e _))
      (add_le_add_left (Nat.cast_le.mpr (logFactor_mono e)) _) (by positivity) (by positivity)
  exact a.fst.pair ((Paid.input.pair a).seq
    (Fixed.var.snd.fst.payTab (Fixed.num 0)
      (show Fixed F (fun r : (Tray F × Ids) × ℕ => columnAt r.1.1 (r.1.2.2 r.2)) by circuit)
      _ t v))

end Layout
end Pale
end NR15.Flag.Ordered

