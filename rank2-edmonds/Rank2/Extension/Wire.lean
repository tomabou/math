import Rank2.Extension.Spectrum
import Rank2.Pencil
import Rank2.Rules

/-! Replacing every scalar by a small matrix throughout a typed program.
Static data, indices and flags are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]

abbrev Block (I : Type) : Wire := Mat I I

@[reducible] def encode (I : Type) : Wire → Wire
  | .field => Block I
  | .fixed ι => .fixed ι
  | .prod a b => .prod (encode I a) (encode I b)
  | .table ι a => .table ι (encode I a)

def Rel (s : Spectrum I K L) (i : I) :
    (A : Wire) → (encode I A) K → A L → Prop
  | .field, a, x => s.See i a x
  | .fixed _, a, x => a = x
  | .prod A B, a, x => Rel s i A a.1 x.1 ∧ Rel s i B a.2 x.2
  | .table _ A, a, x => ∀ j, Rel s i A (a j) (x j)

abbrev Machine (I : Type) (A B : Wire) :=
  Code (Both (Block I) (encode I A)) (Both (Block I) (encode I B))

structure Kit (I : Type) where
  lit : Bool → Code (Block I) (Block I)
  bin : Arith → Machine I (Both Scalar Scalar) Scalar
  zero : Machine I Scalar Flag

variable [DecidableEq K] [DecidableEq L] {A B C : Wire}

def exec (p : Code A B) (x : A K) := p.run (fun _ => 0) x

def Sim (s : Spectrum I K L) (c : ℕ) (p : Code A B) (q : Machine I A B) : Prop :=
  ∀ (E : Sq I K) (x : (encode I A) K) (u : I → A L),
    s.Valid E → (∀ i, s.Live E i → Rel s i A x (u i)) →
    let r := exec q (E,x)
    s.Valid r.val.1 ∧ ∀ i, s.Live r.val.1 i →
      let t := exec p (u i)
      s.Live E i ∧ Rel s i B r.val.2 t.val ∧ r.work ≤ c * t.work

structure Correct (s : Spectrum I K L) (c : ℕ) (k : Kit I) : Prop where
  big : 2 ≤ c
  lit (b : Bool) (E : Sq I K) :
    (∀ i, s.See i (exec (k.lit b) E).val (if b then 1 else 0)) ∧ (exec (k.lit b) E).work ≤ c
  bin (o : Arith) : Sim s c (.op o .fst .snd : Code (Both Scalar Scalar) Scalar) (k.bin o)
  zero : Sim s c (.isZero .arg : Code Scalar Flag) k.zero

namespace Machine
def passive (I : Type) {A B : Wire} (p : Code (encode I A) (encode I B)) :
    Machine I A B := .pair .fst (.seq .snd p)

def keep (p : Machine I A B) (q : Machine I (Both A B) C) : Machine I A C :=
  Code.keep p (.seq (.pair (.seq .snd .fst) (.pair (.seq .fst .snd) (.seq .snd .snd))) q)

def branch (p : Machine I A Flag) (q r : Machine I A B) : Machine I A B :=
  keep (A := A) (B := Flag) (C := B) p
    (.cond (.seq .snd .snd) (.seq (.pair .fst (.seq .snd .fst)) q)
                              (.seq (.pair .fst (.seq .snd .fst)) r))

def pair (p : Machine I A B) (q : Machine I A C) : Machine I A (Both B C) :=
  keep (A := A) (B := B) (C := Both B C) p
    (Code.keep ((Code.pair Code.fst (Code.snd.seq Code.fst)).seq q)
    (.pair (.seq .snd .fst) (.pair (.seq .fst (.seq .snd .snd)) (.seq .snd .snd))))

end Machine
end Rank2.Extension
