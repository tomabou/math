import NR15.Tier.PtQuery
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}

variable {D : I → ℕ}

structure Dimensions (n k d D : ℕ) (x : ℝ) : Prop where
  large : 1 ≤ x
  cycle : cycleTime n k D ≤ x
  bands : (d:ℝ)*cycleTime n k D ≤ x

theorem dims {n k d D b : ℕ} (p : b ≤ 4*d+2) :
    Dimensions n k b D (batchTime n k d D) := by
  have l := cycle_one n k D
  have a : 0 ≤ cycleTime n k D := zero_le_one.trans l
  refine ⟨batch_one ..,le_mul_of_one_le_left a (by linarith [(Nat.cast_nonneg (α:=ℝ) d)]),?_⟩
  apply mul_le_mul_of_nonneg_right _ a
  have y : (b:ℝ) ≤ 4*d+2 := by exact_mod_cast p
  linarith

theorem rows (u : Supply F) (D : ℕ) :
    rowBill (carrier u) (shade u.1.1 u).card ≤
      batchTime u.1.1 u.1.2.1 (shade u.1.1 u).card D := by
  let d := (shade u.1.1 u).card
  let k := u.1.2.1
  let n := u.1.1
  have a := (cycle_bounds n k D).1
  change (n:ℝ)+1+k*(d+1:ℝ) ≤ (4*(d:ℝ)+3)*cycleTime n k D
  refine le_trans (b:=(4*(d:ℝ)+3)*((n:ℝ)+k+1)) ?_
    (mul_le_mul_of_nonneg_left a (by positivity))
  nlinarith [(Nat.cast_nonneg (α:=ℝ) d)]

theorem paid_firstRow (x : I → ((Hints × Ids) × ℕ) × ℕ)
    (D : I → ℕ) :
    Paid F x (fun i => tab 0 (x i).1.2 (firstAt (x i).1.1 (x i).2))
      (fun i => cycleTime (x i).1.2 (x i).1.1.1.1 (D i)) := by
  have b : Budget (fun i => cycleTime (x i).1.2 (x i).1.1.1.1 (D i)) := fun _ => cycle_one ..
  apply Paid.tabulate (n:=fun i => (x i).1.2)
    (f:=fun i => firstAt (x i).1.1 (x i).2) (base:=fun _ => 0)
    b (U:=fun i => logTime (x i).1.1.1.1) (fun _ => logTime_one _) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (cycle_bounds ..).2.1)
    Paid.input.fst.snd ((Fixed.num 0).paid _ b)
  exact ((Paid.input.fst.fst.fst.pair Paid.input.fst.snd).pair Paid.input.snd).seq
    (paid_firstAt _)

theorem paid_columns (x : I → (Hints × Ids) × ℕ)
    (d : ∀ i, Dimensions (x i).2 (x i).1.1.1 (x i).1.2.1 (D i) (T i)) :
    Paid F x (fun i => tab (fun _ => 0) (x i).1.2.1
      (fun c => tab 0 (x i).2 (firstAt (x i).1 c))) T := by
  let count := fun i => (x i).1.2.1
  let rate := fun i => cycleTime (x i).2 (x i).1.1.1 (D i)
  have b : Budget T := fun i => (d i).large
  have r : Budget rate := fun _ => cycle_one ..
  have z := paid_firstRow (F:=F) (fun j : Tick count => (x j.1,j.2.val)) (fun j => D j.1)
  have q : Paid F x count T := Paid.input.fst.snd.fst
  have w := (Fixed.num (F:=F) 0).empty.paid x b
  have l (i) : (count i:ℝ) * rate i ≤ ↑(1:ℕ) * T i := by
    rw [Nat.cast_one,one_mul]
    exact (d i).bands
  exact Paid.tabulate (n:=count) (base:=fun _ _ => (0:ℕ))
    (f:=fun i c => tab 0 (x i).2 (firstAt (x i).1 c)) b r 1 l q w z

theorem paid_prepare (x : I → Opaque F) (D : I → ℕ)
    (v : ∀ i, (ends (x i).1).1 ≤ 4*(shade (x i).1.1.1 (x i).1).card + 2) :
    Paid F x (fun i => prepare (x i))
      (fun i => batchTime (x i).1.1.1 (x i).1.1.2.1
        (shade (x i).1.1.1 (x i).1).card (D i)) := by
  let t := fun i => batchTime (x i).1.1.1 (x i).1.1.2.1
    (shade (x i).1.1.1 (x i).1).card (D i)
  have b : Budget t := fun _ => batch_one ..
  have d (i : I) : Dimensions (x i).1.1.1 (x i).1.1.2.1
      (ends (x i).1).1 (D i) (t i) := dims (v i)
  have s := (Paid.input (F:=F) (a:=x) (T:=t)).fst
  have f : Paid F x (fun i => hints (x i).1) t :=
    s.fst.snd.fst.pair s.fst.snd.snd.fst.snd
  have z : Paid F x (fun i => ends (x i).1) t := s.seq ((paid (fun i => (x i).1)).mono fun i => rows (x i).1 (D i))
  have l : Paid F x (fun i => clock (hints (x i).1)) t := f.seq
    (paid_clock (fun i => hints (x i).1) b fun i => le_trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
      ((le_add_of_nonneg_right zero_le_one).trans ((cycle_bounds ..).1.trans (d i).cycle)))
  have p := paid_columns (F:=F) (T:=t) (D:=D) (fun i => ((hints (x i).1,ends (x i).1),(x i).1.1.1)) d
  have y := ((f.pair z).pair s.fst.fst).seq p
  have out := (Paid.input (a:=x)).pair (z.pair (l.pair y))
  exact out.congr (fun i => by dsimp only [prepare])

end Segments
end Fast
end NR53.Recovery.Mid.Fir
