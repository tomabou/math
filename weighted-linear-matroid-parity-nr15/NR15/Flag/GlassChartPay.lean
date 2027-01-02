import NR15.Flag.GlassRanges

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Branched NR53.Branched.Refill
open NR53.Postorder.Split NR53.Contacts.Remap NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root
variable {D : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {χ : Fin n → Bool}
    {x₀ : Refill.File F}

abbrev Signs (F : Type) := (ℕ × Replace.Packet F) × Postorder.Split.Table × Mem ℕ

def arrival (a : Signs F) (k : ℕ) :=
  tab 0 a.1.1 (entrance a.1.2 a.2.1 k)

def charts (a : Signs F) :=
  ranges a.1.1 a.1.2 a.2.1 a.2.2

def heading (a : Signs F) := Merge.price (a.1.1+a.1.2.1)
def rate (a : Signs F) := ((a.2.1.1:ℝ)+1)*heading a

theorem paid_arrival (a : ι → Signs F × ℕ)
    (h : ∀ i, heading (a i).1 ≤ T i) :
    Paid F a (fun i => arrival (a i).1 (a i).2) T := by
  let X := Signs F × ℕ
  have e : Budget T := fun i => (Merge.floor _).trans (h i)
  refine paySearch (show Fixed F (fun x : X => x.1.1.1) by circuit)
    (Fixed.num 0) (show Fixed F (fun x : X × ℕ => x.1.1.1.2.1) by circuit)
    (show Fixed F (fun x : (X × ℕ) × ℕ =>
      reach x.1.1.1.1.2 x.1.1.1.2.1 x.1.1.2 x.1.2 x.2) by circuit)
    Fixed.right (a:=a) e
    (U:=fun i => (logFactor (a i).1.1.2.1:ℝ)) (fun i => Nat.one_le_cast.mpr (logFactor_pos _))
    ?_ (fun _ _ _ => le_rfl)
  exact fun i => (price_buy (a:=(a i).1.1.1) (n:=(a i).1.1.1+(a i).1.1.2.1) (by omega)
    (Nat.le_add_left _ _)).trans (h i)

theorem paid_charts (a : ι → Signs F) : Paid F a (charts ∘ a) (rate ∘ a) := by
  have u : Budget (heading ∘ a) := fun _ => Merge.floor _
  have v : Budget (rate ∘ a) := fun _ => one_le_mul_of_one_le_of_one_le (by simp) (u _)
  let N := fun i => (a i).2.1.1
  have h (i) : (N i:ℝ)*heading (a i) ≤ rate (a i) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)
  have c := Paid.input (F:=F) (a:=a) (T:=rate ∘ a)
  have d := c.snd.fst.fst
  have f := ((Fixed.num (F:=F) 0).empty.paid a v)
  have r := Paid.tabulate (n:=N) (f:=fun i => arrival (a i))
    v u 1 (fun i => by rw [Nat.cast_one,one_mul];exact h i) d f
    (paid_arrival _ (fun _ => le_rfl))
  refine c.snd.fst.pair (r.pair ?_)
  let b := fun i k j => (a i).2.2 (k*(a i).1.1+j)
  refine Paid.tabulate (n:=N) (f:=fun i k => tab 0 (a i).1.1 (b i k)) v u 1
    (fun i => by rw [Nat.cast_one,one_mul];exact h i) d f ?_
  let w := fun y : Tick N => (a y.1,y.2.val)
  let X := Signs F × ℕ
  exact Fixed.payTab (show Fixed F (fun x : X => x.1.1.1) by circuit) (Fixed.num 0)
    (show Fixed F (fun x : X × ℕ => x.1.1.2.2 (x.1.2*x.1.1.1.1+x.2)) by circuit)
    w (fun y => u y.1) (fun y => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (Merge.base _))

end NR15.Flag.Glass
