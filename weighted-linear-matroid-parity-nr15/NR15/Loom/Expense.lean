import NR15.Loom.Live

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

def atlas (x : Front.Data F) := layout x.1.1 x.1.2 x.2.1 (center x.1.1 x.2.1)

theorem span (f : Mem ℕ) (h n : ℕ) :
    (enumerate (skip f h) n).1 = outside f n h := by
  rw [cells_count]
  simp [cells,outside,skip]

theorem count (p : ∀ i < x.1.2, x.2.1 i < x.1.1) :
    size (atlas x) ≤ 3 * fee x := by
  simp only [size,part,atlas,layout,span,fee,Rake.charge]
  linarith only [Rake.left _ p,Rake.right _ p,Nat.zero_le x.1.1]

theorem pay_atlas (s : ι → Front.Data F) (b : Budget T)
    (p : ∀ i, ((s i).1.1:ℝ) ≤ T i) (q : ∀ i, ((s i).1.2:ℝ) ≤ T i) :
    Paid F s (fun i => atlas (s i)) T := by
  have t := Paid.input.pair (pay_center s b p)
  have a := Fixed.var (F:=F) (X:=Front.Data F × ℕ)
  have v := Fixed.var (F:=F) (X:=(Front.Data F × ℕ) × ℕ)
  have j := ((v.fst.fst.snd.fst.get v.snd).eq v.fst.snd).neg
  exact t.fst.fst.fst.pair (t.fst.fst.snd.pair
    ((t.seq (a.fst.fst.fst.enumerate j _ b p)).pair (t.seq (a.fst.fst.snd.enumerate j _ b q))))


end NR15.Loom
