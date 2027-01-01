import FastLDMI.HI.Touch

/-!
# Scalar instructions of the uncolored search

Products, labels, bit masks, and matrices are passed by reference.
Mask creation stores the cardinality as it writes the bits. Matrix
access uses the timestamp representation verified in HI.Overlay.
The available index domains are explicit, including the fixed tagged
vertex domain. In particular there is no equality on arbitrary data,
no vector comparison and no scalar instruction evaluating an arbitrary
function.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

inductive Lane (T I R : Type) : Type → Type 1
  | terminals : Lane T I R T
  | real : Lane T I R I
  | reserve : Lane T I R R
  | vertex : Lane T I R (V T I R)

variable {T I R K U A B C : Type}

def Lane.axis (z : Schedule T I R) : Lane T I R U → Axis U
  | .terminals => z.terminals
  | .real => z.real
  | .reserve => z.reserve
  | .vertex => z.axis

inductive Element (T I R : Type) : Type → Type 1
  | number : Element T I R ℕ
  | vertex : Element T I R (V T I R)
  | mask : Element T I R (Finset I)

variable [DecidableEq T] [DecidableEq I] [DecidableEq R]

inductive Atom (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → Type 1 where
  | copy {A} : Atom z K (@id A)
  | left {A B} : Atom z K (@Prod.fst A B)
  | right {A B} : Atom z K (@Prod.snd A B)
  | inL {A B} : Atom z K (@Sum.inl A B)
  | inR {A B} : Atom z K (@Sum.inr A B)
  | absent {A B} : Atom z K (fun _ : A => (none : Option B))
  | present {A} : Atom z K (@some A)
  | truth {A} : Atom z K (fun _ : A => True)
  | falsity {A} : Atom z K (fun _ : A => False)
  | not : Atom z K Not
  | both : Atom z K (fun p : Prop × Prop => p.1 ∧ p.2)
  | either : Atom z K (fun p : Prop × Prop => p.1 ∨ p.2)
  | xor : Atom z K (fun p : Prop × Prop => Xor' p.1 p.2)
  | yes {A} : Atom z K (fun _ : A => true)
  | no {A} : Atom z K (fun _ : A => false)
  | test : Atom z K (fun b : Bool => b = true)
  | zNat {A} : Atom z K (fun _ : A => (0 : ℕ))
  | oneNat {A} : Atom z K (fun _ : A => (1 : ℕ))
  | plus : Atom z K (fun p : ℕ × ℕ => p.1 + p.2)
  | sub : Atom z K (fun p : ℕ × ℕ => p.1 - p.2)
  | double : Atom z K (fun p : ℕ => 2*p)
  | smaller : Atom z K (fun p : ℕ × ℕ => p.1 < p.2)
  | atMost : Atom z K (fun p : ℕ × ℕ => p.1 ≤ p.2)
  | same : Atom z K (fun p : ℕ × ℕ => p.1 = p.2)
  | cast : Atom z K Int.ofNat
  | addInt : Atom z K (fun p : ℤ × ℤ => p.1 + p.2)
  | subInt : Atom z K (fun p : ℤ × ℤ => p.1 - p.2)
  | zero {A} : Atom z K (fun _ : A => (0 : K))
  | one {A} : Atom z K (fun _ : A => (1 : K))
  | isZero : Atom z K (fun a : K => a = 0)
  | neg : Atom z K (fun a : K => -a)
  | add : Atom z K (fun p : K × K => p.1 + p.2)
  | minus : Atom z K (fun p : K × K => p.1 - p.2)
  | times : Atom z K (fun p : K × K => p.1 * p.2)
  | inv : Atom z K (fun a : K => if a = 0 then 0 else a⁻¹)
  | div : Atom z K (fun p : K × K => if p.2 = 0 then 0 else p.1 / p.2)
  | len {A U} (l : Lane T I R U) : Atom z K (fun _ : A => (l.axis z).len)
  | eq {U} (l : Lane T I R U) : Atom z K (fun p : U × U => p.1 = p.2)
  | bit {U} (l : Lane T I R U) : Atom z K (fun p : Finset U × U => p.2 ∈ p.1)
  | count {U} (l : Lane T I R U) : Atom z K (@Finset.card U)
  | key : Atom z K (fun i : ℕ => z.reserve.indices[i]?)
  | get {U} (el : Element T I R U) :
      Atom z K (fun p : (V T I R → U) × V T I R => p.1 p.2)
  | entry : Atom z K (fun p : Mat (V T I R) K × V T I R × V T I R =>
      p.1 p.2.1 p.2.2)
  | physical : Atom z K (fun p : Mat (Axes T I) K × Axes T I × Axes T I =>
      p.1 p.2.1 p.2.2)
  | lookup : Atom z K (fun p : Directory (V T I R) × ℕ => p.1.lookup p.2)
  | low : Atom z K (fun p : Directory (V T I R) × ℕ => p.1.low p.2)
  | high : Atom z K (fun p : Directory (V T I R) × ℕ => p.1.high p.2)
  | table : Atom z K (fun b : Board T I R K => b.matrix)
  | ranks : Atom z K (fun b : Board T I R K => b.rank)
  | levels : Atom z K (fun b : Board T I R K => b.level)
  | masks : Atom z K (fun b : Board T I R K => b.mask)
  | used : Atom z K (@Board.used T I R K)
  | seen : Atom z K (@Board.seen T I R K)
  | assigned : Atom z K (@Board.assigned T I R K)
  | active : Atom z K (@Board.active T I R K)
  | owner : Atom z K (@Board.owner T I R K)
  | parent : Atom z K (@Board.parent T I R K)
  | board : Atom z K (@Session.board T I R K)
  | log : Atom z K (@Session.log T I R K)
  | round : Atom z K (@Session.round T I R K)
  | cursor : Atom z K (@Session.cursor T I R K)
  | zone : Atom z K (@LogItem.zone (V T I R))
  | weight : Atom z K (@LogItem.weight (V T I R))
  | live : Atom z K (@LogItem.live (V T I R))
  | name : Atom z K (@LogItem.name (V T I R))
  | forkC : Atom z K (@ForkOut.c (V T I R))
  | forkG : Atom z K (@ForkOut.g (V T I R))
  | forkL : Atom z K (@ForkOut.left (V T I R))
  | forkR : Atom z K (@ForkOut.right (V T I R))
  | frozenA : Atom z K (@Frozen.A T I R K)
  | frozenCuts : Atom z K (@Frozen.cuts T I R K)
  | frozenUsed : Atom z K (@Frozen.used T I R K)
  | frozenP : Atom z K (@Frozen.p T I R K)
  | distance : Atom z K (@Victory.distance T I)
  | makeLog : Atom z K (fun p : V T I R × Finset (V T I R) × Bool × ℕ =>
      LogItem.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
  | makeSession : Atom z K (fun p : Board T I R K × Ledger (V T I R) × ℕ × ℕ =>
      Session.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
  | makeFrozen : Atom z K (fun p : Mat (V T I R) K × Finset R × CutList (V T I R) ×
      (V T I R → ℤ) => Frozen.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
  | makeVictory : Atom z K (fun p : ℕ × Finset T × Finset I => Victory.mk p.1 p.2.1 p.2.2)
  | makeFrame : Atom z K (fun p : Mat (V T I R) K × (V T I R → ℕ) ×
      (V T I R → ℕ) × (V T I R → Finset I) =>
      Frame.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
  | makeBoard : Atom z K (fun p : Frame T I R K × Finset R × Finset I ×
      Finset (V T I R) × Finset (V T I R) × (V T I R → V T I R) × (V T I R → V T I R) =>
      Board.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
  | empty {A B} : Atom z K (fun _ : A => ([] : List B))
  | cons {A} : Atom z K (fun p : A × List A => p.1 :: p.2)

variable [Field K] [DecidableEq K] {z : Schedule T I R}

/-- Cost of one scalar or record instruction. Record creation copies a
fixed tuple of fields. Guards avoid division or inversion at zero.
A matrix read takes two timestamps, a comparison, a branch, a pointer
and an array entry. Numeric directories check their bounds first. -/
def Atom.ticks {f : A → B} (p : Atom z K f) : ℕ :=
  match p with
  | .inv | .div | .lookup | .low | .high | .key => 3
  | .entry => 6
  | .physical => 2
  | .eq .vertex => 4
  | .xor => 5
  | .makeBoard => 7
  | .makeLog | .makeSession | .makeFrozen | .makeFrame => 4
  | .makeVictory => 3
  | .cons => 2
  | _ => 1

end FastLDMI.HI.Code
