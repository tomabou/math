import NR15.Rim.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}


def atTime (r : Bool) (t k : ℕ) := if r then Mouth.slot t k else k
def walk (r : Bool) (v : Args F) :=
  scan v.2.2 (fun k => turn r v.2.1 v.1.1.1 v.1.1.2 (atTime r v.1.2 k))

def allot (r : Bool) (s : Guide F) (u b t : ℕ) :=
  1 + ∑ k ∈ range t, turnFee r s u b k

theorem time_sum (r : Bool) (t : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range t, f (atTime r t k)) = ∑ k ∈ range t, f k := by
  cases r
  · rfl
  simp only [atTime,ite_true,Mouth.slot,add_comm _ 1,← Nat.sub_sub]
  exact sum_range_reflect f t

theorem pay_walk (r : Bool) (v : ι → Args F) :
    Paid F v (fun i => walk r (v i) (v i).1.2)
      (fun i => (allot r (v i).2.1 (v i).1.1.1 (v i).1.1.2 (v i).1.2:ℝ)) := by
  let n := fun i => (v i).1.2
  let f := fun i => turnFee r (v i).2.1 (v i).1.1.1 (v i).1.1.2
  let U := fun i k => (f i (atTime r (n i) k):ℝ)
  have b : ∀ i k, 1 ≤ U i k := fun _ _ => Nat.one_le_cast.mpr (Nat.le_add_right _ _)
  refine Paid.amortized (n:=n) (s:=fun i => walk r (v i)) (U:=U)
    (fun _ => Nat.one_le_cast.mpr (Nat.le_add_right _ _)) (fun i k _ => b i k) 1 ?_
    Paid.input.fst.snd Paid.input.snd.snd ?_
  · intro i
    unfold U
    rw [← Nat.cast_sum,time_sum,allot,Nat.cast_one,one_mul]
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  let z := fun j : Tick n => ((v j.1,j.2.val),walk r (v j.1) j.2.val)
  have w : Fixed F (fun a : (Args F × ℕ) × Grid F =>
      ((a.1.1.1.1,atTime r a.1.1.1.2 a.1.2),a.1.1.2.1,a.2)) := by circuit
  exact (w.paid z (fun j => b j.1 j.2.val)).seq (pay_turn r _)


end NR15.Rim
