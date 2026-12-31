import Rank2.Internal.BagOrder

/-! Quadratic primality test and extraction of a prescribed prime bag
by three passes of the rectangular refinement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Cut Frag
open scoped Classical
variable {m : ℕ} {D : Fin m → Fin m → Prop} {f h l : Fin m → Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {x y r zero : Fin m}

def isId (m : ℕ) : Code (Track m) Flag :=
  every fun i => .seq (.pair (.atIdx .arg i) (.addr i)) (Bridge.Scene.same m)

theorem isId_ok (g : Gauge K) (f : Fin m → Fin m) :
    Tests g (isId m) f (Discrete f) (m*17+1) 12 := by
  have h := Cost.arg (low_track g f)
  have a := Tests.every (fun i => Tests.equal (h.get i) (Cost.addr g _ i))
  rw [Fintype.card_fin] at a
  exact a

def test (zero x y : Fin m) : Code (Edges m) Flag := .seq (solve zero x y) (isId m)
def testW (m : ℕ) := solveW m + (m*17+1)

theorem test_ok (g : Gauge K) (hz : zero.val = 0) (q : Graph D) (n : x ≠ y) :
    ∃ f, Pieces D x y f ∧
      Tests g (test zero x y) (matrix D) (Discrete f) (testW m) 12 := by
  obtain ⟨f,hf,he⟩ := solve_ok g hz q n
  obtain ⟨v,hv,hr⟩ := isId_ok g f
  exact ⟨_,he,v,hf.seq hv,hr⟩

def primality (hm : 5 ≤ m) : Code (Edges m) Flag :=
  let o : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  let r : Fin m := ⟨2,by omega⟩
  both (test o y r) (both (test o o r) (test o o y))

def primeW (m : ℕ) := testW m + (testW m + (testW m + 2) + 2)

theorem primality_ok (g : Gauge K) (hm : 5 ≤ m) (q : Graph D) :
    Tests g (primality hm) (matrix D) (Naji.Prime D) (primeW m) 12 := by
  let o : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,by omega⟩
  let r : Fin m := ⟨2,by omega⟩
  have xy : o ≠ y := fun e => by have : (0:ℕ) = 1 := congrArg Fin.val e; omega
  have xr : o ≠ r := fun e => by have : (0:ℕ) = 2 := congrArg Fin.val e; omega
  have yr : y ≠ r := fun e => by have : (1:ℕ) = 2 := congrArg Fin.val e; omega
  obtain ⟨f,hf,af⟩ := test_ok (zero := o) g rfl q yr
  obtain ⟨h,hh,ah⟩ := test_ok (zero := o) g rfl q xr
  obtain ⟨l,hl,al⟩ := test_ok (zero := o) g rfl q xy
  exact (af.both (ah.both al)).iff (primes q hf hh hl xy xr yr (by simpa using hm)).symm

abbrev Triple (m : ℕ) := Both (Track m) (Both (Track m) (Track m))

def decideAt (a : Code (Triple m) (Track m)) (i j : Fin m) (d : SelectV (Triple m) m) :
    SelectV (Triple m) m :=
  .cond (.seq (.pair (a.atIdx i) (a.atIdx j)) (Bridge.Scene.same m)) (.addr j) d

theorem decideAt_ok {z : Triple m K} {a : Code (Triple m) (Track m)}
    (ha : Cost g a z f 0 0) (i j : Fin m) {v : Fin m} {n : ℕ}
    {d : SelectV (Triple m) m} (hd : Cost g d z v n 12) (hn : 1 ≤ n) :
    Cost g (decideAt a i j d) z (if f i = f j then j else v) (17+n) 12 := by
  refine ((Tests.equal (ha.get i) (ha.get j)).choose (w' := n) (h' := 12) ?_ ?_).weaken
    (by omega) (by decide)
  · intro e; rw [ite_eq_left e]; exact (Cost.addr g _ _).weaken hn (by decide)
  · intro e; rw [ite_eq_right e]; exact hd

def group (x y r : Fin m) : Code (Triple m) (Track m) :=
  .tab fun i => decideAt .fst i x (decideAt (.seq .snd .fst) i y
    (decideAt (.seq .snd .snd) i r (.atIdx .fst i)))

theorem group_ok (g : Gauge K) (x y r : Fin m) (f h l : Fin m → Fin m) :
    Cost g (group x y r) (f,h,l) (owner x y r f h l) (m*55) 12 := by
  have a := Cost.fst (D := Both (Track m) (Track m)) (low_track g f) (h,l)
  have z := Peek.snd (A := Track m) (B := Both (Track m) (Track m)) g f (h,l)
  have b := z.left.cost (low_track g h)
  have c := z.right.cost (low_track g l)
  refine tab_track (w := 53) ?_
  intro i
  have h₁ := decideAt_ok a i x (decideAt_ok b i y
    (decideAt_ok c i r ((a.get i).weaken le_rfl (by decide)) (by decide))
    (by decide)) (by decide)
  unfold owner; convert h₁ using 1; congr!

def pack (zero x y r : Fin m) : Code (Edges m) (Track m) :=
  .seq (.pair (solve zero y r) (.pair (solve zero x r) (solve zero x y))) (group x y r)

def packW (m : ℕ) := solveW m + (solveW m + solveW m) + m*55

theorem pack_ok (g : Gauge K) (hz : zero.val = 0) (q : Roots D x y r) :
    Yields g (pack zero x y r) (matrix D) (Cluster D x y r) (packW m) 12 := by
  obtain ⟨f,hf,af⟩ := solve_ok g hz q.graph (q.graph.ne q.yedge)
  obtain ⟨h,hh,ah⟩ := solve_ok g hz q.graph (q.graph.ne q.xedge)
  obtain ⟨l,hl,al⟩ := solve_ok g hz q.graph q.ne
  exact ⟨_,(hf.pair (hh.pair hl)).seq (group_ok g x y r f h l),
    (Three.mk q af ah al).cluster⟩

end Rank2.Internal.Bag
