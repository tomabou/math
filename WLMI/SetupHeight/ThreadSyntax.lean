import WLMI.SetupHeight.ThreadMachine
import WLMI.Extension.ThreadTime

/-! # Syntactic erasure commutes with every constructor of parameter threading -/
noncomputable section
namespace WLMI.ThreadBits
open Model
open Twin (Tree Instruction tree)
variable {K D X Y : Type} [Field K] [DecidableEq K] {s : Param ℚ K D}

def delay (a : Twin.Tree) : ℕ → Twin.Tree
  | 0 => a
  | k+1 => .seq (.atom .copy) (delay a k)

def probe (a : Twin.Tree) (U k : ℕ) : Twin.Tree :=
  .option (.alarm k a) (.atom .copy) (delay (.atom .fst) (3*(U-1-k)+1))

def probes (a : Twin.Tree) (U : ℕ) : ℕ → Twin.Tree
  | 0 => a
  | k+1 => .seq (probe a U k) (probes a U k)

def uniform (a : Twin.Tree) (U T : ℕ) := delay (probes a U U) (T-padded U U)

def wrap (a : Twin.Tree) := delay a 2

def shuffle : Twin.Tree :=
  .pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.atom .snd)) (.atom .snd))

def reorder (a : Twin.Tree) : Twin.Tree := .seq shuffle a

def feed (a : Twin.Tree) (U : ℕ) := delay (reorder (wrap a)) (toll U 3-7)

def compile (g : Instruction → Twin.Tree) (U : ℕ) : Twin.Tree → Twin.Tree
  | .atom a => uniform (g a) (U-1) (pace U*a.ticks-2)
  | .seq c d => .seq (.pair (.atom .fst) (compile g U c)) (compile g U d)
  | .pair c d => delay (.pair (wrap (compile g U c)) (wrap (compile g U d))) (toll U 1-2)
  | .branch c a b =>
    delay (.branch (wrap (compile g U c)) (wrap (compile g U a)) (wrap (compile g U b))) (toll U 1-2)
  | .option c a b =>
    delay (.option (wrap (compile g U c)) (delay (wrap (compile g U a)) 7)
      (reorder (wrap (compile g U b)))) (toll U 2-9)
  | .sum c a b =>
    delay (.sum (wrap (compile g U c)) (reorder (wrap (compile g U a)))
      (reorder (wrap (compile g U b)))) (toll U 2-9)
  | .table n c => delay (.table n (feed (compile g U c) U)) (toll U 1-2)
  | .stream n a c => delay (.stream n (wrap (compile g U a)) (feed (compile g U c) U)) (toll U 2-2)
  | .fold n a c => delay (.fold n (wrap (compile g U a)) (feed (compile g U c) U)) (toll U 1-2)
  | .unwind p a c => delay (.unwind (wrap (compile g U p))
      (wrap (compile g U a)) (feed (compile g U c) U)) (toll U 2-2)
  | .repeatUntil n a c =>
    delay (.repeatUntil n (wrap (compile g U a)) (feed (compile g U c) U)) (toll U 2-2)
  | .alarm t c => delay (.alarm (pace U*t) (wrap (compile g U c))) (toll U 5-2)

theorem tree_delay (c : Cmd ℚ X Y) (k : ℕ) : tree (c.delay k) = delay (tree c) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Cmd.delay,tree,ih,delay,Twin.instruction]

theorem tree_probes (c : Cmd ℚ X Y) (U k : ℕ) : tree (c.probes U k) = probes (tree c) U k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Cmd.probes,Cmd.probe,tree,tree_delay,ih,probes,probe,Twin.instruction]

def Matches (s : Param ℚ K D) (g : Instruction → Twin.Tree) :=
  ∀ {X Y : Type} {f : X → Y} (a : Atom K f), tree (s.unit a) = g (Twin.instruction a)

theorem tree_thread {g : Instruction → Twin.Tree} (h : Matches s g) (U : ℕ) (c : Cmd K X Y) :
    tree (Cmd.thread s U c) = compile g U (tree c) := by
  unfold Matches at h
  induction c <;>
    simp only [Cmd.thread,Cmd.uniform,Cmd.wrap,Cmd.feed,Cmd.reorder,tree_delay,tree_probes,
      tree,compile,uniform,wrap,feed,reorder,shuffle,Twin.ticks_exact, *] <;> rfl

end WLMI.ThreadBits
end
