import WLMI.Extension.ThreadTime
import WLMI.Language.InterpretAtom

/-! # Local changes to a program realizing arithmetic in a field extension -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup.Warp
open Twin (tree Instruction)
open Model

structure Cells where
  kzero : Twin.Tree
  kone : Twin.Tree
  kadd : Twin.Tree
  ksub : Twin.Tree
  kmul : Twin.Tree
  kinv : Twin.Tree
  test : Twin.Tree

def cell (s : Cells) : Instruction → Twin.Tree
  | .kzero => s.kzero
  | .kone => s.kone
  | .kadd => s.kadd
  | .ksub => s.ksub
  | .kmul => s.kmul
  | .kinv => s.kinv
  | .test => s.test
  | op => .seq (.atom .snd) (.atom op)

def delay (c : Twin.Tree) : ℕ → Twin.Tree
  | 0 => c
  | n+1 => .seq (.atom .copy) (delay c n)

def probe (c : Twin.Tree) (U k : ℕ) : Twin.Tree :=
  .option (.alarm k c) (.atom .copy) (delay (.atom .fst) (3*(U-1-k)+1))

def probes (c : Twin.Tree) (U : ℕ) : ℕ → Twin.Tree
  | 0 => c
  | k+1 => .seq (probe c U k) (probes c U k)

def uniform (c : Twin.Tree) (U T : ℕ) : Twin.Tree :=
  delay (probes c U U) (T-padded U U)

def wrap (c : Twin.Tree) := delay c 2
def reorder (c : Twin.Tree) : Twin.Tree :=
  .seq (.pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))) c
def feed (c : Twin.Tree) (U : ℕ) := delay (reorder (wrap c)) (toll U 3-7)

def transform (s : Cells) (U : ℕ) : Twin.Tree → Twin.Tree
  | .atom a => uniform (cell s a) (U-1) (pace U*a.ticks-2)
  | .seq c d => .seq (.pair (.atom .fst) (transform s U c)) (transform s U d)
  | .pair c d => delay (.pair (wrap (transform s U c)) (wrap (transform s U d))) (toll U 1-2)
  | .branch c a b =>
    delay (.branch (wrap (transform s U c)) (wrap (transform s U a))
      (wrap (transform s U b))) (toll U 1-2)
  | .option c a b =>
    delay (.option (wrap (transform s U c)) (delay (wrap (transform s U a)) 7)
      (reorder (wrap (transform s U b)))) (toll U 2-9)
  | .sum c a b =>
    delay (.sum (wrap (transform s U c)) (reorder (wrap (transform s U a)))
      (reorder (wrap (transform s U b)))) (toll U 2-9)
  | .table n c => delay (.table n (feed (transform s U c) U)) (toll U 1-2)
  | .stream n a c => delay (.stream n (wrap (transform s U a))
      (feed (transform s U c) U)) (toll U 2-2)
  | .fold n a c => delay (.fold n (wrap (transform s U a))
      (feed (transform s U c) U)) (toll U 1-2)
  | .unwind p a c =>
    delay (.unwind (wrap (transform s U p)) (wrap (transform s U a))
      (feed (transform s U c) U)) (toll U 2-2)
  | .repeatUntil n a c =>
    delay (.repeatUntil n (wrap (transform s U a))
      (feed (transform s U c) U)) (toll U 2-2)
  | .alarm fuel c => delay (.alarm (pace U*fuel) (wrap (transform s U c))) (toll U 5-2)

variable {K L X Y Z D : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {s : Param K L D}

def gates (s : Param K L D) : Cells :=
  ⟨tree (@s.kzero Unit),tree (@s.kone Unit),tree s.kadd,tree s.ksub,tree s.kmul,
    tree s.kinv,tree s.test⟩

def Stable (s : Param K L D) : Prop :=
  ∀ X : Type, tree (@s.kzero X) = (gates s).kzero ∧ tree (@s.kone X) = (gates s).kone

theorem cell_ok (h : Stable s) {f : X → Y} (a : Atom L f) :
    tree (s.unit a) = cell (gates s) (Twin.instruction a) := by
  cases a with
  | kzero => exact (h _).1
  | kone => exact (h _).2
  | _ => rfl

theorem delay_ok (c : Cmd K X Y) (n : ℕ) : tree (c.delay n) = delay (tree c) n := by
  induction n <;> simp_all only [Cmd.delay,tree,delay,Twin.instruction]

theorem probe_ok (c : Cmd K X Y) (U k : ℕ) : tree (c.probe U k) = probe (tree c) U k := by
  simp only [Cmd.probe,probe,tree,delay_ok,Twin.instruction]

theorem probes_ok (c : Cmd K X Y) (U k : ℕ) :
    tree (c.probes U k) = probes (tree c) U k := by
  induction k <;> simp_all only [Cmd.probes,tree,probes,probe_ok]

theorem uniform_ok (c : Cmd K X Y) (U T : ℕ) :
    tree (c.uniform U T) = uniform (tree c) U T := by
  simp only [Cmd.uniform,uniform,delay_ok,probes_ok]

theorem reorder_ok (c : Cmd K (D × X × Y) Z) : tree c.reorder = reorder (tree c) := rfl

theorem wrap_ok (c : Cmd K X Y) : tree c.wrap = wrap (tree c) := delay_ok _ _

theorem feed_ok (c : Cmd K (D × X × Y) Z) (U : ℕ) :
    tree (c.feed U) = feed (tree c) U := by
  simp only [Cmd.feed,feed,delay_ok,reorder_ok,wrap_ok]

theorem ok (h : Stable s) (U : ℕ) (c : Cmd L X Y) :
    tree (c.thread s U) = transform (gates s) U (tree c) := by
  induction c <;> simp_all only [tree,Cmd.thread,transform,uniform_ok,delay_ok,
    wrap_ok,reorder_ok,feed_ok,cell_ok h,Twin.ticks_exact]
  rfl

end WLMI.Setup.Warp
