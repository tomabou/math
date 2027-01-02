import NR15.Tier.Yard
/-! Numerical programs for the ordinary chart, trial, and O3 input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  (x : I → Hand F) {T : I → ℝ}

theorem fixed_rows : Fixed F (fun x : Hand F => rows x) := by circuit
theorem fixed_pairs : Fixed F (fun x : Hand F => pairs x) := by circuit
theorem fixed_twice : Fixed F (fun x : Hand F => 2*pairs x) := by circuit
theorem fixed_rack : Fixed F (fun x : Hand F => rack x) := by circuit
theorem fixed_query : Fixed F (fun z : ((Hand F × Saved F) × ℕ) × ℕ =>
    query z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit

theorem yard_budget : Budget (fun i => yard (x i)) := fun _ => yard_ok _

theorem paid_grid : Paid F x (fun i => grid (x i)) (fun i => yard (x i)) :=
  Fixed.payRect fixed_rows fixed_twice
    (show Fixed F (fun z : (Hand F × ℕ) × ℕ => cell z.1.1 z.1.2 z.2) by circuit)
    _ (yard_budget x) (fun i => room _ (by have := rack_bound (x i);omega) (Nat.le_add_right ..))

theorem paid_needle : Paid F x (fun i => needle (x i)) (fun i => yard (x i)) :=
  Fixed.payTab fixed_twice (Fixed.lit 0)
    (show Fixed F (fun z : Hand F × ℕ => Wire.Reader.exposed (map z.1) (Q z.1)
      (axisAt z.1 z.2) (root z.1)) by circuit) _ (yard_budget x) (fun _ => yard_line _)

theorem paid_index : Paid F x (fun i => indices (x i)) (fun i => yard (x i)) :=
  Fixed.payTab fixed_twice (Fixed.num 0) Fixed.right _ (yard_budget x) (fun _ => yard_line _)

theorem paid_scene : Paid F x (fun i => scene (x i)) (fun i => yard (x i)) := by
  have b := yard_budget x
  have t := paid_needle x
  have z := (fixed_rows.paid x b).pair t
  have w := z.seq (Fixed.enumerate Fixed.left
    (show Fixed F (fun g : (ℕ × Mem F) × ℕ => decide (g.1.2 g.2 ≠ 0)) by circuit)
    _ b (fun i => covered (x i) _ (by have := rack_bound (x i);omega)))
  have y := w.thenFixed (show Fixed F (fun l : Ids => decide (0 < l.1)) by circuit) b
  exact ((fixed_rows.paid x b).pair ((fixed_pairs.paid x b).pair y)).pair
    (((paid_index x).pair (paid_grid x)).pair (t.pair (t.pair ((Fixed.int 0).empty.paid x b))))

theorem paid_changes : Paid F x (fun i => changeList (x i)) (fun i => yard (x i)) :=
  paid_scan fixed_twice
    ((Fixed.num 0).pair ((Fixed.num 0).empty.pair (Fixed.num 0).empty))
    (show Fixed F (fun z : (Hand F × ℕ) × Index =>
      if altered z.1.1 z.1.2 then Stream.append z.2 z.1.2 else z.2) by circuit)
    _ (yard_budget x) (fun _ => yard_line _)

theorem paid_data (u : ∀ i, yard (x i) ≤ T i) (s : ∀ i, ((file (x i)).1:ℝ) ≤ T i) :
    Paid F x (fun i => data (x i)) T := by
  have b := (yard_budget x).grow u
  have l (i) := (yard_line (x i)).trans (u i)
  have v (i) := (Nat.cast_le.mpr (show pairs (x i) ≤ 2*pairs (x i) by omega)).trans (l i)
  have a := fixed_rows.paid x b
  have d := fixed_pairs.paid x b
  have c := Fixed.payTab fixed_pairs (Fixed.int 0)
    (show Fixed F (fun z : Hand F × ℕ => charge z.1 (idx z.1 z.2)) by circuit) x b v
  have e := Fixed.payTab fixed_pairs (Fixed.bit false)
    (show Fixed F (fun z : Hand F × ℕ => Gather.major z.1.1 z.2) by circuit) x b v
  have f := Fixed.payTab fixed_twice (Fixed.num 0)
    (show Fixed F (fun z : Hand F × ℕ => axisAt z.1 z.2) by circuit) x b l
  have w := Fixed.payTab fixed_pairs (Fixed.num 0) Fixed.right x b v
  have g := Fixed.enumerate (show Fixed F (fun z : Hand F => (file z).1) by circuit)
    (show Fixed F (fun z : Hand F × ℕ => owns z.1 z.2) by circuit) x b s
  have m := (show Fixed F (fun z : Hand F => file z) by circuit).paid x b
  exact ((a.pair d).pair (((paid_grid x).mono u).pair c)).pair
    (e.pair ((w.pair f).pair (g.fst.pair (g.snd.pair m))))

end NR15.Tier.Deal
