import NR15.Loom.Layout

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

theorem fix_size : Fixed F (fun d => size d) := by circuit

theorem fix_index : Fixed F (fun d : Layout × ℕ => index d.1 d.2) := by circuit

def changeCell (b : Grid F) (i j : ℕ) (t : F) :=
  store b i (store (b i) j t)

def applyAt (d : Layout) (b : Grid F) (k : ℕ) (a : Grid F) :=
  let e := index d k
  changeCell a e.1 e.2 (b e.1 e.2)

def fill (d : Layout) (b : Grid F) := scan (fun _ _ => 0) (applyAt d b) (size d)

theorem pay_fill {s : ι → X} {d : X → Layout} {g : (X × ℕ) × ℕ → F}
    (p : Fixed F d) (u : Fixed F g) (b : Budget T)
    (w : ∀ i, ((size (d (s i))):ℝ) ≤ T i) :
    Paid F s (fun i => fill (d (s i)) (fun r c => g ((s i,r),c))) T := by
  have a := Fixed.var (F:=F) (X:=(X × ℕ) × Grid F)
  have z := ((a.fst.fst.seq p).pair a.fst.snd).seq fix_index
  have j := ((a.fst.fst.pair z.fst).pair z.snd).seq u
  exact (p.seq fix_size).payScan (Fixed.lit 0).empty.empty
    (a.snd.put z.fst ((a.snd.get z.fst).put z.snd j)) _ b w


end NR15.Loom
