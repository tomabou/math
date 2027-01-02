import NR15.Last.Eliminate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

open NR53.Elim

theorem pay_positions (f : ∀ i, fee₁ (b i) (r i) ≤ fee i) :
    Paid F (unpack a b r g) (fun i => positions (a i) (b i) (r i)) fee := by
  have h : Budget fee := fun i => (unit_fee _ _).trans (f i)
  have x := Fixed.var (F:=F) (X:=Request F × Mem ℕ)
  have z := Fixed.var (F:=F) (X:=(Request F × Mem ℕ) × ℕ)
  apply (Paid.input.pair (pay_label f)).seq
  apply (x.fst.fst.snd.fst.fst.inc (.num 1)).enumerate
    ((z.fst.snd.get z.snd).lt z.fst.fst.fst.snd.snd.fst) _ h
  exact fun i => (wide_box (Nat.succ_pos (b i).1) (Nat.le_add_left _ (r i).1)
    (by norm_num : (2:ℝ) ≤ 5/2)).1.trans (f i)

theorem pay_strip (f : ∀ i, fee₁ (b i) (r i) ≤ fee i) (le : ∀ i, (g i:ℝ) ≤ fee i) :
    Paid F (unpack a b r g) (fun i => strip (a i) (b i) (r i) (g i)) fee := by
  have h : Budget fee := fun i => (unit_fee _ _).trans (f i)
  let B := Request F × Mem ℕ × Stack
  have x := Fixed.var (F:=F) (X:=B)
  have z := Fixed.var (F:=F) (X:=B × ℕ)
  have pos := z.fst.snd.snd.snd.get z.snd
  have n := fixed_lesser x.snd.snd.fst x.fst.snd
  have pre : Paid F (unpack a b r g) (fun i =>
      (unpack a b r g i,label (a i) (b i) (r i),positions (a i) (b i) (r i))) fee :=
    Paid.input.pair ((pay_label f).pair (pay_positions f))
  apply pre.seq
  let bag : I → B := fun i => (unpack a b r g i,label (a i) (b i) (r i),positions (a i) (b i) (r i))
  have bd (i : I) : (amount (a i) (b i) (r i) (g i) : ℝ) ≤ fee i :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (le i)
  exact ((n.paid bag h).pair (n.payTab (.num 0) (z.fst.fst.fst.snd.fst.snd.get pos) bag h bd)).pair
    (n.payTab (.num 0) (z.fst.fst.fst.snd.snd.snd.get (z.fst.snd.fst.get pos)) bag h bd)


end NR15.Last
