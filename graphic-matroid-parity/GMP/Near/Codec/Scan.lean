import GMP.Near.Codec.First

/-!
# Serial scan of the first-coordinate hosts

One pass over five names per ancestor visit gives a row's ordinary
list code and two flags. At a point terminal both flags may be true.
On the query side, the same scan tests the 32 possible row codes.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed
open GMP.Near.Fixed

abbrev Stop := Host × Bool × Bool × ℕ
abbrev StopArgs (k : ℕ) := Frame × Entry k × ℕ

def stations (k H : ℕ) := steps (arity k) H * 5

def atHost (k : ℕ) (z : StopArgs k) : Host :=
  let i := z.2.2/5
  (tower (arity k) (z.1,z.2.1.1,i),z.2.2%5)

def scan (f : Bool) (k : ℕ) (z : StopArgs k) : Stop :=
  let x := z.1
  let a := z.2.1
  let p := atHost k z
  let w := cell x p
  let active := admissibleHost (x,a.1,p) && used f k (x,a,w)
  let small := tiny f k (x,a,w)
  (p,active && (f || !small),active && small,code f k (x,a,w))

def list (v : Stop) := listId v.1 v.2.2.2

def response (f : Bool) (z : Frame × Stop × ℕ) :=
  let p := cell z.1 z.2.1.1
  let a := z.2.1.2.2.2
  mode f z.1 p z.2.2 a

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def atHostFormula (k : ℕ) : Formula F (atHost k) := by
  fixed_formula [towerFormula (F := F) (arity k)]

def scanFormula (f : Bool) (k : ℕ) : Formula F (scan f k) := by
  fixed_formula [atHostFormula (F := F) k,hostFormula (F := F),usedFormula (F := F) f k,
    tinyFormula (F := F) f k,codeFormula (F := F) f k]

def responseFormula (f : Bool) : Formula F (response f) := by
  fixed_formula [dotFormula (F := F)]

end Syntax

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f : Bool} {p q : Host} {v : Stop}

structure Described (x : Frame) (a : Entry k) (f : Bool) (s : Stop) : Prop where
  normal : s.2.1 = true ↔ Ordinary f x a s.1
  direct : s.2.2.1 = true ↔ Early f x a s.1
  number : s.2.2.2 = column x f a s.1

theorem Loaded.scan (r : Loaded x R f a) (h : Sound x R K) (fit : x.H ≤ x.D^36)
    (hi : i < stations k x.H) :
    Described x a f (Codec.scan f k (x,a,i)) := by
  let p := atHost k (x,a,i)
  have iff : Place x a.1.1 p ↔ Scanned x a.1 (arity k) p := by
    refine ⟨fun w => ⟨?_,w⟩,And.right⟩
    have lt := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr hi
    exact (r.index.tower_live h.toReady fit lt (h.tree.reg.positive w.1.1).ne').1
  have test : admissibleHost (x,a.1,p) = true ↔ Scanned x a.1 (arity k) p :=
    host_iff.trans iff
  refine ⟨?_,?_,rfl⟩
  · simp only [Codec.scan,Bool.and_eq_true,Bool.or_eq_true,used_iff]
    change ((admissibleHost (x,a.1,p) = true ∧ Used f x a (cell x p)) ∧ _) ↔ _
    rw [test]
    simp only [Ordinary,First,Open]
    cases f <;> simp [p, ← tiny_iff]
  simp only [Codec.scan,Bool.and_eq_true,used_iff,tiny_iff]
  change ((admissibleHost (x,a.1,p) = true ∧ Used f x a (cell x p)) ∧ _) ↔ _
  rw [test]
  rfl

theorem Loaded.find (r : Loaded x R f a) (h : Sound x R K) (fit : x.H ≤ x.D^36)
    (yes : Scanned x a.1 (arity k) p) :
    ∃ j < stations k x.H, (Codec.scan f k (x,a,j)).1 = p := by
  obtain ⟨i,hi,eq⟩ := r.index.tower_hit h.toReady fit yes.1
  refine ⟨_,pack_lt hi yes.2.2.1,?_⟩
  change atHost k (x,a,i*5+p.2) = p
  simp only [atHost,pair_div _ yes.2.2.1,pair_mod _ yes.2.2.1,eq]

theorem Described.list_eq (s : Described x a f v) : list v = source x f a v.1 := by
  rw [list,s.number]
  rfl

theorem Described.reply_eq (s : Described x a (!f) v) :
    response f (x,v,i) = valueAt x f a v.1 i := by
  simp only [response,s.number,valueAt]

theorem Described.valid (s : Described x a f v) (ok : v.2.1 = true) :
    list v < listCount x := by
  rw [s.list_eq]
  exact (s.normal.mp ok).1.1.2.number (code_lt ..)

end GMP.Near.Codec
