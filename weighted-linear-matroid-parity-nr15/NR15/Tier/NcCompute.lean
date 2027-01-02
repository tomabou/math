import NR15.Tier.NaFields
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
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}

open Phys.Reader.Collect.Balance Front
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {k D : ℕ} {J : Type*} {T : J → ℝ}


abbrev Drive (F : Type) := ((Opaque F × ℕ) × ℕ) × Partial F

def ask (y : Drive F) (t : Bool) : Front.Pile F × ℤ :=
  let i := y.1.1.2
  let u := y.1.1.1.1
  let k := atSlot u y.1.2
  (y.1.1.1.2 i,if t then y.2.1 + spent u i k else y.2.1)

theorem ask_fixed (t : Bool) :
    Fixed F (fun y : Drive F => ask y t) := by
  cases t <;> dsimp only [ask] <;> wireStep

theorem steady (x : J → Drive F) {H : J → ℕ}
    (b : ∀ j, (((x j).1.1.1.2 (x j).1.1.2).2.1 ≤ H j)) :
    Paid F x (fun j => reverseStep (x j).1.1.1 (x j).1.1.2 (x j).1.2 (x j).2)
      (fun j => (logFactor (H j):ℝ)) := by
  have h : Budget (fun j => (logFactor (H j):ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  have v (t : Bool) : Paid F x
      (fun j => Phys.Reader.Collect.Balance.probe (ask (x j) t).1 (ask (x j) t).2)
      (fun j => (logFactor (H j):ℝ)) :=
    ((ask_fixed t).paid x h).seq ((paid_probe _).mono fun j =>
      Nat.cast_le.mpr (logFactor_mono (b j)))
  have w : Fixed F (fun r : Drive F × F × F =>
      let y := r.1
      let i := y.1.1.2
      let u := y.1.1.1.1
      let k := atSlot u y.1.2
      (y.2.1+spent u i k, store y.2.2 k
        (if pivot u k = i then (1:F) else if active u k i then r.2.1-r.2.2 else 0))) := by
    wireStep
  exact (Paid.input.pair ((v true).pair (v false))).thenFixed w h

def cellTime (k D : ℕ) : ℝ := ((k:ℝ)+1)*logFactor D
def stockTime (n k D : ℕ) : ℝ := ((n:ℝ)+1)*cellTime k D

theorem safe_cell (k D : ℕ) : 1 ≤ cellTime k D :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (Nat.one_le_cast.mpr (logFactor_pos D))

theorem safe_stock (n k D : ℕ) : 1 ≤ stockTime n k D :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (safe_cell ..)

theorem paid_reverse (a : J → Opaque F × ℕ) {H : J → ℕ}
    (b : ∀ j, ((a j).1.2 (a j).2).2.1 ≤ H j) :
    Paid F a (fun j => reverse (a j).1 (a j).2 (a j).1.1.1.2.1)
      (fun j => cellTime (a j).1.1.1.2.1 (H j)) := by
  have e : Budget (fun j => cellTime (a j).1.1.1.2.1 (H j)) := fun j => safe_cell ..
  apply Paid.loop (s:=fun j => reverse (a j).1 (a j).2) (n:=fun j => (a j).1.1.1.2.1)
    e (U:=fun j => (logFactor (H j):ℝ)) (Budget.of_nat (fun _ => logFactor_pos _)) 1
  · intro j
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · exact Paid.input.fst.fst.fst.snd.fst
  · exact ((Fixed.int 0).pair (Fixed.lit 0).empty).paid _ e
  exact steady _ (fun j => b j.1)

theorem paid_transposed (a : J → Opaque F) {H : J → ℕ}
    (b : ∀ j, Bounded (a j).2 (a j).1.1.1 (H j)) :
    Paid F a (fun j => transposed (a j))
      (fun j => stockTime (a j).1.1.1 (a j).1.1.2.1 (H j)) := by
  have e : Budget (fun j => stockTime (a j).1.1.1 (a j).1.1.2.1 (H j)) :=
    fun j => safe_stock ..
  apply Paid.tabulate (base:=fun _ => fun _ => 0) (n:=fun j => (a j).1.1.1)
    (f:=fun j i => (reverse (a j) i (a j).1.1.2.1).2)
    e (U:=fun j => cellTime (a j).1.1.2.1 (H j)) (fun _ => safe_cell ..) 1
  · intro j
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans (safe_cell ..))
  · exact Paid.input.fst.fst.fst
  · exact (Fixed.lit 0).empty.paid _ e
  exact (paid_reverse _ (fun j => b j.1 _ j.2.isLt)).snd

theorem paid_recover (a : J → Opaque F) {H : J → ℕ}
    (b : ∀ j, Bounded (a j).2 (a j).1.1.1 (H j)) :
    Paid F a (fun j => recover (a j))
      (fun j => stockTime (a j).1.1.1 (a j).1.1.2.1 (H j)) := by
  let t := fun j => stockTime (a j).1.1.1 (a j).1.1.2.1 (H j)
  have e : Budget t := fun j => safe_stock ..
  have x := Fixed.var (F:=F) (X:=Opaque F × Grid F)
  have y := Fixed.var (F:=F) (X:=((Opaque F × Grid F) × ℕ) × ℕ)
  have r (j) : ((a j).1.1.2.1:ℝ) ≤ t j ∧ ((a j).1.1.1:ℝ) ≤ t j ∧
      ((a j).1.1.2.1:ℝ) * (a j).1.1.1 ≤ t j := by
    have l : 1 ≤ (logFactor (H j):ℝ) := Nat.one_le_cast.mpr (logFactor_pos _)
    unfold t stockTime cellTime
    rw [← mul_assoc]
    have o := le_mul_of_one_le_right (a:=(((a j).1.1.1:ℝ)+1)*((a j).1.1.2.1+1:ℝ))
      (by positivity) l
    exact ⟨(by nlinarith), (by nlinarith), (by nlinarith)⟩
  have v := Paid.input (F:=F) (a:=a) (T:=t)
  have z := (v.pair (paid_transposed a b)).seq
    (x.fst.fst.fst.snd.fst.payRect x.fst.fst.fst.fst
      ((y.fst.fst.snd.get y.snd).get y.fst.snd) _ e r)
  have q := v.fst.fst
  exact (q.fst.pair (q.snd.fst.pair (q.snd.snd.fst.pair z))).pair v.fst.snd

end NR53.Recovery.Mid.Fir

