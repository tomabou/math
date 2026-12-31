import Rank2.Prime.ParityTiles

/-! A constant number of matrix multiplications and a square elimination
implement the update used between the two recursive calls. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Elim Cut

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool} {g : Gauge K} {N b w u n C G h d : ℕ}

structure Engines (I J : Type) where
  aa : MM.Product (Pair I) (Pair I) (Pair I)
  ab : MM.Product (Pair I) (Pair J) (Pair I)
  ba : MM.Product (Pair J) (Pair I) (Pair I)
  bb : MM.Product (Pair J) (Pair J) (Pair I)
  sol : Solve (Pair I) (Pair I)

structure Works (E : Engines I J) (n w u C G : ℕ) : Prop where
  hn : 0 < n
  hi : Fintype.card (Pair I) ≤ n
  hj : Fintype.card (Pair J) ≤ n
  aa : MM.Valid E.aa w C
  ab : MM.Valid E.ab w C
  ba : MM.Valid E.ba w C
  bb : MM.Valid E.bb w C
  sol : Gauss E.sol u (4*n) G

variable [DecidableEq I] {E : Engines I J}

def twist (f : I → T) : Code (Tagged T I) (Square I) := .matrix (scale f)

def block (E : Engines I J) (f : I → T) : Code (Tagged T I) (Square I) :=
  .call Cost.plusM (.matrix (blank T))
    (.call E.aa (.call E.aa (twist f) (tile f f I)) (twist f))

def shifted (E : Engines I J) (f : I → T) (q : J → T) :
    Code (Tagged T I) (Square J) :=
  .call Code.minusM (tile q q I)
    (.call E.bb
      (.call E.ba (.call E.ba (tile q f I) (twist f)) (((block E f).seq E.sol).seq .snd))
      (.call E.ab (twist f) (tile f q I)))

def blockH (n C b h : ℕ) := 7 + prodH n C (prodH n C (b+2) h) (b+2) + 3

def shiftedH (n C G b h : ℕ) :=
  let r := solveH n G (blockH n C b h)
  let l := prodH n C (prodH n C h (b+2)) r
  let z := prodH n C (b+2) h
  h + prodH n C l z + 3

theorem block_ok (hw : Works E n w u C G)
    (hc : ∀ i, height g (c i) ≤ b) (hh : Small g h H) (f : I → T) (s : I → Bool) :
    Cost g (block E f) ((H,c),s) (packet (sub H f f) s (c ∘ f))
      (65*(n*n)+2*w) (blockH n C b h) := by
  have ht : Cost g (twist f) ((H,c),s) (tilt s (c ∘ f)) (13*(n*n)) (b+2) :=
    (Cost.matrix (scale_ok hc f H s)).weaken (Code.area hw.hn hw.hi hw.hi (by decide)) le_rfl
  have hb : Cost g (.matrix (blank T)) ((H,c),s) (dummy s : Panel I K) (13*(n*n)) 7 :=
    (Cost.matrix (blank_ok g H c s)).weaken (Code.area hw.hn hw.hi hw.hi (by decide)) le_rfl
  have hm := ht.matMul (tile_ok hh c s f f hw.hn hw.hi hw.hi) hw.aa hw.hi hw.hi hw.hi
  have hp : Cost.plusW (Pair I) (Pair I) ≤ 13*(n*n) :=
    Code.area hw.hn hw.hi hw.hi (by decide)
  rw [packet,tilt_transpose]
  exact (hb.matAdd (hm.matMul ht hw.aa hw.hi hw.hi hw.hi)).weaken (by omega) le_rfl

theorem shifted_ok (hw : Works E n w u C G)
    (hc : ∀ i, height g (c i) ≤ b) (hh : Small g h H) (f : I → T) (q : J → T)
    (hd : (packet (sub H f f) s (c ∘ f)).det ≠ 0) :
    Cost g (shifted E f q) ((H,c),s)
      (transition (sub H f f) (sub H f q) (sub H q f) (sub H q q) s (c ∘ f))
      (143*(n*n)+6*w+u) (shiftedH n C G b h) := by
  have ht : Cost g (twist f) ((H,c),s) (tilt s (c ∘ f)) (13*(n*n)) (b+2) :=
    (Cost.matrix (scale_ok hc f H s)).weaken (Code.area hw.hn hw.hi hw.hi (by decide)) le_rfl
  have hi := invert_cost (block_ok hw hc hh f s) hw.sol hw.hi hd
  have hl := (tile_ok hh c s q f hw.hn hw.hj hw.hi).matMul ht hw.ba hw.hj hw.hi hw.hi
  have hr := ht.matMul (tile_ok hh c s f q hw.hn hw.hi hw.hj) hw.ab hw.hi hw.hi hw.hj
  have hm := (hl.matMul hi hw.ba hw.hj hw.hi hw.hi).matMul hr hw.bb hw.hj hw.hi hw.hj
  have hp : Cost.plusW (Pair J) (Pair J) ≤ 13*(n*n) :=
    Code.area hw.hn hw.hj hw.hj (by decide)
  rw [transition,tilt_transpose]
  exact ((tile_ok hh c s q q hw.hn hw.hj hw.hj).matSub hm).weaken (by omega) le_rfl

end Rank2.Parity

