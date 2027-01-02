import NR15.Tier.VaFee
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

variable {I : Type*} {T : I → ℝ}
  (H : I → Hand F) (U : I → Offer F) (t : I → Ids) (b : I → Mem ℕ)
  (v : ∀ i, smallRows (H i) (t i) ≤ rack (H i)) (l : ∀ i, yard (H i) ≤ T i)
  (c : ∀ i, ((Deal.file (H i)).1:ℝ) ≤ T i)

abbrev Work (F : Type) := Hand F × Offer F × Ids × Mem ℕ
abbrev work (i : I) := (H i,U i,t i,b i)
include v l

theorem pay_scheme :
    Paid F (work H U t b) (fun i => scheme (H i) (U i) (t i) (b i)) T := by
  let c := fun i => 2*pairs (H i)+rack (H i)
  let m := fun i => (t i).1
  let L := fun i => (c i:ℝ)
  have r : Budget T := (yard_budget H).grow l
  have p : Budget L := Budget.of_nat (fun i => lt_of_lt_of_le (rack_pos _) (Nat.le_add_left ..))
  have g (i) : (m i:ℝ)*L i ≤ ↑(1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    have w : m i ≤ rack (H i) := ((Nat.le_add_left ..).trans (Nat.le_succ _)).trans (v i)
    exact (room _ w (k:=c i) le_rfl).2.2.trans (l i)
  apply Paid.tabulate (n:=m) (base:=fun _ => Wave.nullOp F)
    (f:=fun i k => crop (H i) (b i) ((U i).2.2.2.1 ((t i).2 k))) r p 1 g
    Paid.input.snd.snd.fst.fst ((show Fixed F (fun _ : Work F => Wave.nullOp F) by circuit).paid _ r)
  have z : Fixed F (fun y : Work F × ℕ =>
      (y.1.1,y.1.2.2.2,y.1.2.1.2.2.2.1 (y.1.2.2.1.2 y.2))) := by circuit
  exact (z.paid _ (fun j : Tick m => p j.1)).seq
    (pay_crop (fun j : Tick m => H j.1) (fun j => b j.1)
      (fun j => (U j.1).2.2.2.1 ((t j.1).2 j.2.val))
      (fun j => p j.1) (fun j => Nat.cast_le.mpr (Nat.le_add_right ..)))

theorem pay_build :
    Paid F (work H U t b) (fun i => build (H i) (U i) (t i) (b i)) T := by
  have r : Budget T := (yard_budget H).grow l
  let z := work H U t b
  have a : Fixed F (fun y : Work F => smallRows y.1 y.2.2.1) := by circuit
  have d : Fixed F (fun y : Work F => smallCols y.1 y.2.2.1) := by circuit
  have k (i) := fee (v i)
  have e : Fixed F (fun y : (Work F × ℕ) × ℕ =>
    Wave.fetch (Level.count y.1.1.2.1.1.1) y.1.1.2.1.2.2.2.2
      (axisAt y.1.1.1 y.1.2) (axisAt y.1.1.1 y.2)) := by circuit
  have c := Fixed.payRect a d e z r (fun i =>
    ⟨(k i).1.trans (l i),(k i).2.1.trans (l i),(k i).2.2.trans (l i)⟩)
  have y := Fixed.payTab a ((Fixed.num 0).pair (.num 0))
    (show Fixed F (fun y : Work F × ℕ =>
      readAt y.1.2.1 y.1.2.2.1 y.1.2.2.2 (Deal.rows y.1.1) y.2) by circuit)
    z r (fun i => (k i).1.trans (l i))
  have w := Fixed.payTab d ((Fixed.num 0).pair (.num 0))
    (show Fixed F (fun y : Work F × ℕ =>
      readAt y.1.2.1 y.1.2.2.1 y.1.2.2.2 (2*pairs y.1.1) y.2) by circuit)
    z r (fun i => (k i).2.1.trans (l i))
  exact ((a.pair d).paid z r).pair (c.pair ((pay_scheme H U t b v l).pair (y.pair w)))

end NR15.Tier.Deal.Mini
