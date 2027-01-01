import FastLDMI.Audit.OverlaySteps.Codec

/-! The elementary operations used by border, pivot, and deletion. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI

variable {T I R K A B C D U : Type} {z : Schedule T I R}
    [Field K] [DecidableEq K]
    {n m k : ℕ}
    {f : A → B} {g : A → C} {h : B → C} {p : A → Prop}

namespace Realize
open Format

variable {a : Format A}

def zero (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) :
    Realize (n := 1) (z := z) (K := K) a (direct K) (Cell.op (A := A) .zero) :=
  ⟨fun _ => ⟨0,[.literal]⟩,fun _ => rfl,fun _ => rfl⟩

def one (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) :
    Realize (n := 1) (z := z) (K := K) a (direct K) (Cell.op (A := A) .one) :=
  ⟨fun _ => ⟨1,[.literal]⟩,fun _ => rfl,fun _ => rfl⟩

variable {q : A → Prop} {s : Cell z K p n} {u : Cell z K q m}

def bnot (P : Realize a bit s) : Realize a bit s.not :=
  P.seq ⟨fun x => ⟨!(x:Bool),[.boolean]⟩, by intro x; cases (show Bool from x) <;> simp,
    fun _ => rfl⟩

def both (P : Realize a bit s) (Q : Realize a bit u) : Realize a bit (s.and u) :=
  (P.pair Q).seq ⟨fun x => ⟨x.1 && x.2,[.boolean]⟩,
    by intro x; simp [bit],fun _ => rfl⟩

def either (P : Realize a bit s) (Q : Realize a bit u) : Realize a bit (s.or u) :=
  (P.pair Q).seq ⟨fun x => ⟨x.1 || x.2,[.boolean]⟩,
    by intro x; simp [bit],fun _ => rfl⟩

variable {x y : A → K} {c : Cell z K x n} {d : Cell z K y m}

def isZero (P : Realize a (direct K) c) : Realize a bit (c.use .isZero) :=
  P.seq ⟨fun t => ⟨decide ((t:K) = 0),[.zero]⟩,
    by intro t; simp,fun _ => rfl⟩

def neg (P : Realize a (direct K) c) : Realize a (direct K) (c.use .neg) :=
  P.seq ⟨fun t => ⟨-(t:K),[.neg]⟩,fun _ => rfl,fun _ => rfl⟩

def add (P : Realize a (direct K) c) (Q : Realize a (direct K) d) :
    Realize a (direct K) (c.binary d .add) :=
  (P.pair Q).seq ⟨fun t => ⟨(t.1:K) + t.2,[.add]⟩,fun _ => rfl,fun _ => rfl⟩

def sub (P : Realize a (direct K) c) (Q : Realize a (direct K) d) :
    Realize a (direct K) (c.binary d .minus) :=
  (P.pair Q).seq ⟨fun t => ⟨(t.1:K) - t.2,[.sub]⟩,fun _ => rfl,fun _ => rfl⟩

def mul (P : Realize a (direct K) c) (Q : Realize a (direct K) d) :
    Realize a (direct K) (c.binary d .times) :=
  (P.pair Q).seq ⟨fun t => ⟨(t.1:K) * t.2,[.mul]⟩,fun _ => rfl,fun _ => rfl⟩

def safeInv (x : K) : Log K :=
  if x = 0 then ⟨0,[.zero,.branch,.literal]⟩ else ⟨x⁻¹,[.zero,.branch,.inv]⟩

def safeDiv (x y : K) : Log K :=
  if y = 0 then ⟨0,[.zero,.branch,.literal]⟩ else ⟨x/y,[.zero,.branch,.div]⟩

def inv (P : Realize a (direct K) c) : Realize a (direct K) c.inv :=
  let Q : Realize (direct K) (direct K) (Cell.op (z := z) (K := K) .inv) :=
    ⟨safeInv,by intro t; unfold safeInv; simp [Format.direct]; split <;> rfl,
      by intro t; unfold safeInv; split <;> rfl⟩
  (P.seq Q).cast (by intro t; split <;> simp_all)

def div (P : Realize a (direct K) c) (Q : Realize a (direct K) d) :
    Realize a (direct K) (c.div d) :=
  let X : Realize ((direct K).pair (direct K)) (direct K) (Cell.op (z := z) (K := K) .div) :=
    ⟨fun t => safeDiv t.1 t.2,
      by intro t; unfold safeDiv; simp [Format.direct]; split <;> rfl,
      by intro t; simp only [safeDiv]; split <;> rfl⟩
  ((P.pair Q).seq X).cast (by intro t; split <;> simp_all)

variable [DecidableEq T] [DecidableEq I] [DecidableEq R]


variable {u₁ v₁ : A → (V T I R)} {i : Cell z K u₁ n} {j : Cell z K v₁ m}

def eqV (P : Realize a (direct (V T I R)) i) (Q : Realize a (direct (V T I R)) j) :
    Realize a bit (i.eqV j) :=
  (P.pair Q).seq ⟨fun t => ⟨decide ((t.1 : (V T I R)) = t.2),[.tag,.tag,.tag,.compare]⟩,
    by intro t; simp,fun _ => rfl⟩

def hasV [Fintype T] [Fintype I] [Fintype R]
    {w : A → Finset (V T I R)} {l : Cell z K w k}
    (P : Realize a (marks (V T I R)) l) (Q : Realize a (direct (V T I R)) i) :
    Realize a bit (l.hasV i) :=
  (P.pair Q).seq ⟨fun t => ⟨t.1 t.2,[.read]⟩,
    by intro t; simp [marks],fun _ => rfl⟩

def entry {w : A → Mat (V T I R) K} {l : Cell z K w k}
    (P : Realize a (matrix (V T I R) K) l) (Q : Realize a (direct (V T I R)) i)
    (Y : Realize a (direct (V T I R)) j) : Realize a (direct K) (l.entry i j) :=
  (P.pair (Q.pair Y)).seq
    ⟨fun t => fetch t.1 t.2.1 t.2.2,fun _ => rfl,fun _ => rfl⟩

end Realize
end FastLDMI.Audit.OverlaySteps
