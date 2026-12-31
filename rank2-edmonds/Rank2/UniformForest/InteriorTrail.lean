import Rank2.UniformForest.InteriorSeats
import Rank2.UniformForest.Travel

/-! A route stops on reaching its root. This is the same word as
the logical route with the stored (proof-side) tree depth as fuel.
In particular, no depths have to be recomputed or tabulated. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
namespace Trail

abbrev Atom (m p : ℕ) := Circuit.Sum (Key m (Channel p) Unit)

structure Path (m : ℕ) where
  root : Fin m
  parent : Fin m → Fin m

structure Exact (s : Path m) (T : Tree B) : Prop where
  root : s.root = T.root
  up : ∀ i, B i = true → s.parent i = T.parent i

variable {s : Path m} {i j : Fin m}

def run (s : Path m) (j : Channel p) (up : Bool) :
    ℕ → Fin m → List (Atom m p)
  | 0,_ => []
  | n+1,i =>
    if i=s.root then [] else
    let a := s.parent i
    (if up then -edge j a i else edge j i a) :: run s j up n a

theorem word (h : Exact s T) (hi : B i = true) (hn : T.depth i ≤ n)
    (j : Channel p) (up : Bool) :
    run s j up n i = route T j up (T.depth i) i := by
  induction n generalizing i with
  | zero =>
    rw [run,Nat.eq_zero_of_le_zero hn,route]
  | succ n ih =>
    rw [run,h.root]
    by_cases he : i=T.root
    · rw [he,T.base,route,ite_eq_left rfl]
    rw [ite_eq_right he,h.up i hi,T.up _ hi he,route]
    rw [T.up _ hi he] at hn
    exact congrArg (List.cons _) (ih (T.stays _ hi) (by omega))

open Duo

def bad (s : Path m) (n : ℕ) (c d : Channel p) (i j : Fin m) (u : Tag) :
    Test (Key m (Channel p) Unit) :=
  let a := cross (terminal i c) (Tag.west d i j u)
  let b := cross (terminal j c) (Tag.east d i j u)
  ⟨a :: (run s c true n i ++ run s c false n j),
    b :: (run s c true n j ++ run s c false n i),false⟩

theorem bad_eq (h : Exact s T) (hi : B i = true) (hj : B j = true)
    (hn : count B ≤ n) (c d : Channel p) (u : Tag) :
    bad s n c d i j u = Circuit.bad T c d i j u := by
  simp only [bad,Circuit.bad,num,den,
    word h hi ((T.depth_lt hi).le.trans hn),word h hj ((T.depth_lt hj).le.trans hn)]

def cable (s : Path m) (c : Channel p) (a : Fin m → Fin 2) (i : Fin m) :
    Travel.Rules m p :=
  .single (Circuit.entry (i,a i) c) :: if i=s.root then [] else
    [.single (edge c (s.parent i) i),.single (edge c i (s.parent i))]

@[macro_inline] def tie (s : Path m) (r : Road m)
    (c : Channel p) (a : Fin m → Fin 2) : Travel.Rules m p :=
  (names r).items.flatMap (cable s c a)

theorem tie_eq (h : Exact s T) (hr : r.Fits B) (c : Channel p) (a : Fin m → Fin 2) :
    tie s r c a = Circuit.tie T c a := by
  rw [tie,listed hr,Circuit.tie]
  refine List.flatMap_congr ?_
  intro i hi
  rw [cable,h.root,h.up _ (Finset.mem_filter.mp (mem_ordered.mp hi)).2]
  rfl

@[macro_inline] def trace (l : Layout Y) (o : Ref Y) : Path m :=
  ⟨o.root,fun i => (l.physical.read i).parent⟩

theorem trace_ok (l : Layout Y) (o : Ref Y) :
    Exact (trace l o) (Y.forest.tree o.idx) :=
  ⟨o.ok,fun i hi => (l.valid.parent i).trans (Y.cover.parent_on _ _ hi)⟩

end Trail
end Rank2.UniformForest.Interior
