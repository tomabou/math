import FastLDMI.Arbor.Cell

/-!
# Costed array language for changes to a price forest

All indices range over finite tagged unions of integer intervals.
A record holds scalar fields or references. Mask membership reads one
bit. Constructing a mask visits every index. There is no literal for
an arbitrary array and no built-in comparison of arrays.

The two indices of Code are a static bound and the value function.
Run.lean supplies the interpreter for actual dynamic costs.
-/
open LDMI Matrix
namespace FastLDMI.Micro
open Star Scan Motion Arbor

inductive Atom (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → Type 1 where
  | copy {A} : Atom K (@id A)
  | left {A B} : Atom K (@Prod.fst A B)
  | right {A B} : Atom K (@Prod.snd A B)
  | read {V B} (d : Axis V) : Atom K (fun x : (V → B) × V => x.1 x.2)
  | test {V} [DecidableEq V] (d : Axis V) : Atom K (fun x : Finset V × V => decide (x.2 ∈ x.1))
  | rows {I J} : Atom K (fun M : Matrix I J K => (M : I → J → K))
  | matrix {I J} : Atom K (fun M : I → J → K => Matrix.of M)
  | eq {V} [DecidableEq V] (d : Axis V) : Atom K (fun x : V × V => decide (x.1 = x.2))
  | inl {A B} : Atom K (@Sum.inl A B)
  | inr {A B} : Atom K (@Sum.inr A B)
  | no {A B} : Atom K (fun _ : A => (none : Option B))
  | yes {A} : Atom K (@some A)
  | flag {A} (v : Bool) : Atom K (fun _ : A => v)
  | kind {A} (v : Kind) : Atom K (fun _ : A => v)
  | isKind (k : Kind) : Atom K (fun x : Kind => decide (x = k))
  | not : Atom K Bool.not
  | both : Atom K (fun x : Bool × Bool => x.1 && x.2)
  | either : Atom K (fun x : Bool × Bool => x.1 || x.2)
  | zero {A} : Atom K (fun _ : A => (0 : K))
  | one {A} : Atom K (fun _ : A => (1 : K))
  | isZero : Atom K (fun a : K => decide (a = 0))
  | neg : Atom K (@Neg.neg K _)
  | plus : Atom K (fun x : K × K => x.1 + x.2)
  | minus : Atom K (fun x : K × K => x.1 - x.2)
  | times : Atom K (fun x : K × K => x.1 * x.2)
  | divide : Atom K (fun x : K × K => if x.2 = 0 then 0 else x.1 / x.2)
  | init {A} : Atom K (fun _ : A => (0 : ℕ))
  | inc : Atom K (fun x : ℕ => x + 1)
  | add : Atom K (fun x : ℕ × ℕ => x.1 + x.2)
  | less : Atom K (fun x : ℕ × ℕ => decide (x.1 < x.2))
  | small {A} (n : ℕ) (h : n ≤ 256) : Atom K (fun _ : A => (n : ℤ))
  | cast : Atom K (fun n : ℕ => (n : ℤ))
  | sign : Atom K (@Neg.neg ℤ _)
  | sum : Atom K (fun x : ℤ × ℤ => x.1 + x.2)
  | diff : Atom K (fun x : ℤ × ℤ => x.1 - x.2)
  | product : Atom K (fun x : ℤ × ℤ => x.1 * x.2)
  | half : Atom K (fun x : ℤ => x / 2)
  | le : Atom K (fun x : ℤ × ℤ => decide (x.1 ≤ x.2))
  | lt : Atom K (fun x : ℤ × ℤ => decide (x.1 < x.2))
  | same : Atom K (fun x : ℤ × ℤ => decide (x.1 = x.2))
  | tags {V} : Atom K (@State.tag V K)
  | kinds {V} : Atom K (@State.kind V K)
  | group {V} : Atom K (@Decision.group V K)
  | mode {V} : Atom K (@Decision.mode V K)
  | label {V} : Atom K (@Decision.row V K)
  | makeData {V} : Atom K (fun x : (V → V) × Matrix V V K × (V → K) =>
      Data.mk x.1 x.2.1 x.2.2)
  | makePlan {V} : Atom K (fun x : (V → V) × (V → Kind) × (V → K) =>
      Decision.mk x.1 x.2.1 x.2.2)

  | bed {V} : Atom K (@Store.toBed V K)
  | forest {V} : Atom K (@Store.nodes V K)
  | roots {V} : Atom K (@Bed.m V K)
  | prices {V} : Atom K (@Bed.q V K)
  | contacts {V} : Atom K (@Bed.B V K)
  | makeBed {V} : Atom K (fun x : (V → V) × (V → ℤ) × Matrix V V K =>
      Bed.mk x.1 x.2.1 x.2.2)
  | makeStore {V} : Atom K (fun x : Bed V K × (V → Twig V K) => Store.mk x.1 x.2)
  | unpack {V} : Atom K (@Arbor.unpack V K)
  | point {A V} : Atom K (fun _ : A => (Twig.point : Twig V K))
  | leaf {V} : Atom K (fun x : Matrix V V K × Matrix V V K => Twig.pair x.1 x.2)
  | fork {V} : Atom K (fun x : Payload V K => Twig.fork x.1 x.2.1 x.2.2.1 x.2.2.2)

variable {K A B : Type} [Field K] [DecidableEq K]

def Atom.time {f : A → B} (a : Atom K f) : ℕ := match a with
  | .divide => 3
  | .makePlan | .makeData | .makeBed | .makeStore | .unpack | .leaf | .fork => 8
  | _ => 1

inductive Code (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → ℕ → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : (a : Atom K f) → Code K a.time f
  | scan {V A B n} [DecidableEq V] {d : Axis V} {f : A → B} :
      Scan.Machine.Code d K n f → Code K n f
  | pair {A B C n m} {f : A → B} {g : A → C} :
      Code K n f → Code K m g → Code K (n+m+2) (fun x => (f x,g x))
  | seq {A B C n m} {f : A → B} {g : B → C} :
      Code K n f → Code K m g → Code K (n+m+1) (fun x => g (f x))
  | bind {A B C n m} {f : A → B} {g : A × B → C} :
      Code K n f → Code K m g → Code K (n+m+3) (fun x => g (x,f x))
  | branch {A B n m k} {p : A → Bool} {f g : A → B} :
      Code K k p → Code K n f → Code K m g →
      Code K (k+1+n+m) (fun x => if p x then f x else g x)
  | option {A B C n m k} {p : A → Option C} {f : A → B} {g : A × C → B} :
      Code K k p → Code K n f → Code K m g →
      Code K (k+3+n+m) (fun x => match p x with | none => f x | some y => g (x,y))
  | cases {A B C D n m k} {p : A → C ⊕ D} {f : A × C → B} {g : A × D → B} :
      Code K k p → Code K n f → Code K m g →
      Code K (k+3+n+m) (fun x => Sum.elim (fun y => f (x,y)) (fun y => g (x,y)) (p x))
  | tab {V A B n} (d : Axis V) {f : A × V → B} :
      Code K n f → Code K (4+d.len*(n+4)) (fun x i => f (x,i))
  | mask {V A n} [Fintype V] (d : Axis V) {p : A × V → Bool} :
      Code K n p → Code K (4+d.len*(n+4)) (fun x => Finset.univ.filter (fun i => p (x,i)))
  | fold {V A B n m} (d : Axis V) {f : A → B} {g : (A × V) × B → B} :
      Code K n f → Code K m g → Code K (n+4+d.len*(m+4))
        (fun x => d.indices.foldl (fun y i => g ((x,i),y)) (f x))
  | cap {A B n m} {f : A → B} : Code K n f → n ≤ m → Code K m f

end FastLDMI.Micro
