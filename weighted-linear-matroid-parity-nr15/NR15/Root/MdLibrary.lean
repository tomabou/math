import NR15.Root.MdInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}
open Pack

abbrev Fill (F : Type) := ℕ × Mem (ℤ × F)

theorem paid_encode (a : ι → Fill F) (h : Budget S)
    (e : ∀ i, ((a i).1:ℝ)+1 ≤ S i) :
    Paid F a (fun i => encode (a i).1 (a i).2) S := by
  have f : Fixed F (fun x : Fill F => x.1+1) := by circuit
  have g : Fixed F (fun _ : Fill F => cell ((0:ℤ),(0:F))) := by circuit
  have v : Fixed F (fun x : Fill F × ℕ => cell (x.1.2 x.2)) := by circuit
  exact ((Fixed.num 0).paid a h).pair
    ((f.paid _ h).pair (f.payTab g v a h (fun i => by simpa using e i)))

abbrev Input (F : Type) := Sheet F × ℕ

set_option maxHeartbeats 1800000 in
theorem paid_track (a : ι → Input F) (h : Budget S)
    (e : ∀ i, ((a i).1.bands.1:ℝ)+1 ≤ S i) :
    Paid F a (fun i => (a i).1.track (a i).2) S := by
  have f : Fixed F (fun x : Input F => x.1.bands.1) := by circuit
  have g : Fixed F (fun _ : Input F => fun _ : ℕ => ((0:ℤ),(0:F))) := by circuit
  have v : Fixed F (fun x : (Input F × ℕ) × Mem (ℤ × F) =>
    let z := x.1.1.1
    let i := x.1.1.2
    let k := x.1.2
    store x.2 k (z.date i k,(if k = 0 then 0 else (x.2 (k-1)).2)+z.payment i k)) := by
    simp only [Sheet.date,Sheet.payment,Sheet.place,ite_and]
    circuit
  have m : Fixed F (fun x : Input F × Mem (ℤ × F) =>
    let z := x.1.1
    store x.2 z.bands.1 (z.ages x.1.2 0,if z.bands.1 = 0 then 0 else (x.2 (z.bands.1-1)).2)) := by
    circuit
  exact (Paid.input.pair (f.payScan g v a h (fun i => by linarith [e i]))).seq (m.paid _ h)

theorem paid_single (a : ι → Input F) (h : Budget S)
    (e : ∀ i, ((a i).1.bands.1:ℝ)+1 ≤ S i) :
    Paid F a (fun i => encode (a i).1.bands.1 ((a i).1.track (a i).2)) S :=
  (Paid.input.fst.snd.fst.fst.fst.pair (paid_track a h e)).seq (paid_encode _ h e)

theorem paid_columns (a : ι → Sheet F) (h : Budget S)
    (u : ∀ i, Pack.area (a i).width (a i).bands.1 ≤ S i) :
    Paid F a (fun i => (a i).columns) S := by
  let N := fun i => (a i).width
  let U := fun i => ((a i).bands.1:ℝ)+1
  have y : Budget U := fun i => by simp [U]
  have m : Fixed F (fun _ : Sheet F => encode 0 (fun _ => ((0:ℤ),(0:F)))) := by
    have e : encode 0 (fun _ => ((0:ℤ),(0:F))) =
        (0,1,fun _ => cell ((0:ℤ),(0:F))) := by
      unfold encode
      congr 2
      funext i
      simp [tab]
    have f : Fixed F (fun _ : Sheet F => ((0,1,fun _ => cell ((0:ℤ),(0:F))) : Pile F)) := by circuit
    exact e.symm ▸ f
  refine Paid.tabulate (n:=N) (U:=U) h y 1 ?_ Paid.input.fst.fst (m.paid _ h) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans (y i))) (u i)
  exact paid_single (fun j : Tick N => (a j.1,j.2.val))
    (fun j => y j.1) (fun _ => le_rfl)

abbrev Stock (F : Type) := (ℕ × Replace.Packet F) × Postorder.Split.Table × Mem ℕ

def total (z : Stock F) := decorate z.1.1 z.1.2 z.2.1 z.2.2

def demand (z : Stock F) :=
  (z.1.2.1:ℝ) + Pack.Board.gridTime (board z.1.1 z.1.2) z.2.1

theorem demand_small (z : Stock F) : Pack.area z.1.1 z.2.1.1 ≤ demand z := by
  unfold demand Pack.Board.gridTime Pack.Board.rowTime Pack.area
  refine le_trans ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (Pack.Board.seek_pos _)) (by positivity)

theorem paid_stock (a : ι → Stock F) (b : ∀ i, demand (a i) ≤ S i) :
    Paid F a (fun i => (total (a i)).columns) S := by
  have e := fun i => (demand_small (a i)).trans (b i)
  have h : Budget S := fun i => le_trans (area_budget ..) (e i)
  have g : Fixed F (fun x : Stock F => (board x.1.1 x.1.2,x.2.1)) := by circuit
  have f := (g.paid a h).seq (paid_clocks _ h (fun i =>
    le_trans (le_add_of_nonneg_right (zero_le_one.trans (Pack.Board.grid_pos ..))) (b i))
    (fun i => le_trans (le_add_of_nonneg_left (by positivity)) (b i)))
  have t := (f.pair Paid.input.fst.fst).seq ((paid_ages _).mono e)
  exact (Paid.input.fst.pair (Paid.input.snd.pair (f.pair t))).seq (paid_columns _ h e)

end NR15.Root.Needles
