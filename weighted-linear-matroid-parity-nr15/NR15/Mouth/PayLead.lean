import NR15.Mouth.PayLamp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}


def loopBill (m t : ℕ) := t*(m+1)+1

theorem pay_lead (v : ι → Beam F × ℕ) (b : Budget T)
    (m : ∀ i, (loopBill (v i).1.2.1.1 (v i).2:ℝ) ≤ T i) :
    Paid F v (fun i => lead (v i).1.1 (v i).1.2 (v i).2) T := by
  let l := fun i => (v i).2
  let U := fun i => ((v i).1.2.1.1:ℝ)+1
  have u : Budget U := fun _ => by unfold U; simp
  have lim (i) : (l i:ℝ)*U i ≤ T i := le_trans (by
    unfold U l loopBill;push_cast;linarith) (m i)
  have low (i) : (l i:ℝ) ≤ T i :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (u i)) (lim i)
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  have e : Paid F v (fun i => lights (v i).1.1 (v i).1.2 (v i).2) T := by
    apply Paid.tabulate (n:=l) (U:=U) b u 1 (fun i => by simpa using lim i) x.snd
      (((Fixed.bit false).pair (Fixed.num 0)).paid v b)
    let y := fun j : Tick l => (v j.1,j.2.val)
    have a := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1)
    exact (a.fst.fst.pair a.snd).seq (pay_lamp _ (fun j => u j.1)
      (fun j => le_add_of_nonneg_right zero_le_one))
  exact (x.snd.pair e).seq (pay_winner _ b low)


end NR15.Mouth
