import Rank2.Large.Cache

/-! Materialization and append instructions for the cache, with exact
charged table operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Cache

open Matrix Run Code
variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J]
  {s k b N t H : ℕ} {g : Gauge K} {T : Data I J K s}

def init (s : ℕ) : Code (Mat I J) (Tape I J s) :=
  .pair .arg (.pair (matrix fun _ _ => .lit false) (matrix fun _ _ => .lit false))

def plusM : Code (Both (Mat I J) (Mat I J)) (Mat I J) :=
  matrix fun i j => .add (get .fst i j) (get .snd i j)

def flush (m : MM.Product I J (Fin s)) : Code (Tape I J s) (Tape I J s) :=
  .seq (call plusM base (call m (.seq left tr) right)) (init s)

def flushCost (N t : ℕ) := t + 52*(N*N)
def flushH (N H b : ℕ) := b + prodH N H b b + 3

private theorem zeros (g : Gauge K) {W : Wire} (u : W K)
    (hn : 0 < N) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    Reads g (matrix fun _ _ => .lit false) u (0 : Matrix I J K) (13*(N*N)) 2 := by
  exact (matrix_meets (g := g) (M := 0) (x := u) (f := fun (_ : I) (_ : J) => .lit false)
    (w := 1) (H := 2) (fun _ _ => ⟨rfl,le_rfl,height_zero g⟩)).weaken
    (area hn hi hj (by decide)) le_rfl

theorem init_meets (g : Gauge K) (X : Matrix I J K)
    (hn : 0 < N) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hs : s ≤ N) :
    Meets ((init s).run (height g) X) (Data.fresh X s).tape (26*(N*N)) 2 := by
  have hs' : Fintype.card (Fin s) ≤ N := by simpa
  have hr : Reads g .arg X X 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine (pair_meets hr (pair_meets (zeros (W := Mat I J) g X hn hs' hi) (zeros (W := Mat I J) g X hn hs' hj))).weaken
    ?_ le_rfl
  omega

theorem plus_meets {X Y : Matrix I J K} {c : ℕ} (hx : Small g b X) (hy : Small g c Y)
    (hn : 0 < N) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    Reads g plusM (X,Y) (X+Y) (13*(N*N)) (b+c+3) := by
  have hp : Reads g (.fst : Code (Both (Mat I J) (Mat I J)) _) (X,Y) X 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hq : Reads g (.snd : Code (Both (Mat I J) (Mat I J)) _) (X,Y) Y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  apply Reads.weaken (w := matCost (Fintype.card I) (Fintype.card J) 9)
    (H := b+c+3) _ (area hn hi hj le_rfl) le_rfl
  apply matrix_meets
  intro i j
  exact op_meets .add (get_meets i j hp) (get_meets i j hq)
    (Nat.zero_le _) (Nat.zero_le _) (height_add (hx i j) (hy i j))

theorem flush_meets {m : MM.Product I J (Fin s)} (hm : MM.Valid m t H)
    (ht : T.Good g b k) (hn : 0 < N)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hs : s ≤ N) :
    Meets ((flush m).run (height g) T.tape) (Data.fresh T.total s).tape
      (flushCost N t) (flushH N H b) := by
  have hs' : Fintype.card (Fin s) ≤ N := by simpa
  have hr : Expr g (.seq left tr) T.tape T.leftᵀ (13*(N*N)) b := by
    refine ⟨?_,ht.left.transpose⟩
    exact (seq_meets (left_meets g T) (tr_meets g T.left hn hs' hi)).weaken
      (by omega) (Nat.zero_le _)
  have ht' : Expr g right T.tape T.right 0 b :=
    ⟨(right_meets _ _).weaken le_rfl (Nat.zero_le _),ht.right⟩
  have hp := hr.mul ht' hm hi hs' hj
  have hx := call_meets (base_meets g T) hp.1 (plus_meets ht.base hp.2 hn hi hj)
  have hy := init_meets g T.total hn hi hj hs
  refine (seq_meets hx hy).weaken ?_ ?_
  · unfold flushCost; omega
  · unfold flushH; omega

def store (a : Fin s) : Code (Both (Tape I J s) (Both (Table I Scalar) (Table J Scalar)))
    (Tape I J s) := .pair (.seq .fst base) (.pair
      (.write (.seq .fst left) (.addr a) (.seq .snd .fst))
      (.write (.seq .fst right) (.addr a) (.seq .snd .snd)))

omit [Fintype I] [Fintype J] in
theorem store_meets (g : Gauge K) (T : Data I J K s) (a : Fin s) (u : I → K) (v : J → K) :
    Meets ((store a).run (height g) (T.tape,u,v)) (T.put a u v).tape 4 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

end Rank2.Large.Cache
