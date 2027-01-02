import NR15.Fathom.Mask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}


abbrev QueryData (F : Type) := (Fast.Cache F × Mem ℕ) × (Mem ℕ × Mem ℕ) × Bool × Bool

def testAt (u : QueryData F) :=
  test u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2
def runAt (u : QueryData F) :=
  flags u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2

theorem pay_zone (a : ι → Fast.Ask F) :
    Paid F a (fun i => Fast.zone (a i).1.1.1.1.2.1 (a i).2)
      (fun i => Fast.price (a i).1.1) := by
  let y := Fixed.var (F:=F) (X:=Fast.Ask F × ℕ)
  let t := y.fst.fst.fst
  have r := (y.snd.lt t.fst.fst.snd.fst.fst).branch
    (y.fst.snd.lt (t.fst.fst.snd.fst.snd.get (y.snd.inc (.num 1))).snd) (.bit true)
  let z := Fixed.var (F:=F) (X:=Fast.Ask F)
  have k := Bisect.paid (a:=a) (f:=fun i => Fast.past (a i).1.1.1.1.2.1 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.fst.snd.fst.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact k

abbrev HitAt (F : Type) := QueryData F × ℕ

theorem pay_test (a : ι → HitAt F) :
    Paid F a (fun i => testAt (a i).1 (a i).2) (fun i => Fast.price (a i).1.1.1) := by
  let y := fun i => Fast.price (a i).1.1.1
  have b : Budget y := fun _ => Fast.price_pos _
  have q : Fixed F (fun x : HitAt F =>
      ((x.1.1.1,Fast.peak x.1.1.1.1.1.1 x.2),x.2)) := by wireStep
  have w := q.paid a b
  have v := (Paid.input.pair (w.seq (pay_zone _))).pair (w.seq (Fast.paid_prefix _)).snd.fst.fst
  let f₀ := fun z : (HitAt F × ℕ) × ℕ =>
    let g := z.1.1.1.1.2
    let r := z.1.1.1.2
    let o := z.1.1.2
    let j := z.1.2
    let i := Fast.peak z.1.1.1.1.1.1.1.1 o
    decide (g i < z.2 + 3) && decide (o < r.1.1 j) &&
      (r.2.1 || (if r.2.2 then decide (r.1.2 j ≤ o) else !decide (r.1.2 j ≤ o)))
  have t : Fixed F f₀ := by unfold f₀;wireStep
  refine (v.thenFixed t b).congr ?_
  intro i
  have lem (x y : Bool) : (if x then y else !y) = (x == y) := by cases x <;> cases y <;> rfl
  dsimp only [f₀]
  rw [lem]
  rfl

end NR15.Fathom
