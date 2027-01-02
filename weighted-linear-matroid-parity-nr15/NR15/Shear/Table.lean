import NR15.Shear.Line

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

def one (x : Chart F) (w : ℕ) := len x + cols x * (w+1) + 1
def fee (x : Chart F) (w : ℕ) := 2*len x * one x w + 1

abbrev Round (F : Type) := (Chart F × ℕ) × Grid F

theorem pay_record (z : ι → Round F) (w : ι → ℕ)
    (d : ∀ i, (ask (z i).1.1 (z i).1.2).2.1 ≤ w i) :
    Paid F z (fun i => record (z i).1.1 (z i).1.2 (z i).2)
      (fun i => (one (z i).1.1 (w i):ℝ)) := by
  let t := fun i => (one (z i).1.1 (w i):ℝ)
  have h : Budget t := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have r := Paid.input (F:=F) (a:=z) (T:=t)
  have s := r.fst.seq (pay_ask _ h (fun i =>
    Nat.cast_le.mpr (by unfold one; omega)))
  have b := ((r.fst.fst.pair r.snd).pair s).seq (pay_line _ w h d
    (fun i => Nat.cast_le.mpr (by dsimp only; unfold one; omega)))
  have g := Fixed.var (F:=F) (X:=(Grid F × ℕ) × Mem F)
  exact ((r.snd.pair r.fst.snd).pair b).thenFixed
    (g.fst.fst.put g.fst.snd g.snd) h

theorem pay_table (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Ready (z i) (n i) (c i) (p i)) :
    Paid F z (fun i => table (z i))
      (fun i => (fee (z i) (c i+p i):ℝ)) := by
  let a := fun i => 2*len (z i)
  let u := fun i => (one (z i) (c i+p i):ℝ)
  have t : Budget (fun i => (fee (z i) (c i+p i):ℝ)) :=
    fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have h : Budget u := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have f := (Fixed.num (F:=F) 2).times (Fixed.var (X:=Chart F)).fst.snd.fst
  refine Paid.loop (n:=a) (s:=fun i => book (z i)) t h 1
    (fun i => by rw [Nat.cast_one,one_mul]
                 exact (Nat.cast_mul _ _).symm.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
    (f.paid z t) ((Fixed.lit 0).empty.empty.paid z t) ?_
  exact pay_record (fun i : Tick a => ((z i.1,i.2.val),book (z i.1) i.2.val))
    (fun i => c i.1+p i.1) fun i => ask_length (d i.1) i.2.isLt


end NR15.Shear
