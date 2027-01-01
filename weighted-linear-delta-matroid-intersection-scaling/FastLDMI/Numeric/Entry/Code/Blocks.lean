import FastLDMI.Numeric.Entry.Code.Build

/-!
# Charged expressions for matrix entries

A scalar formula consumes an environment and two indices. A matrix
lookup performs two array reads. Unit edges, block separation and
coordinate changes can be composed without materializing intermediate
matrices.
-/

open Sum LDMI

namespace FastLDMI.Numeric.Entry.Code

variable {A B C D K : Type} [Field K]

abbrev Scalar (M : A → Mat B K) :=
  Expr K (fun z : (A × B) × B => M z.1.1 z.1.2 z.2)

abbrev Column (K : Type) [Field K] (p : A → B → C) :=
  Expr K (fun z : A × B => p z.1 z.2)

namespace Scalar

open Expr

def read {M : A → Mat B K} (m : Expr K M) : Scalar M :=
  let x := here ((A × B) × B)
  ((x.l.l.seq m).get x.l.r).get x.r

def blank (A B : Type) : Scalar (fun _ : A => fun _ _ : B => (0 : K)) :=
  .atom .zero

def map {M : A → Mat B K} {r : A → C → B} (m : Scalar M) (p : Column K r) :
    Scalar (fun a => fun x y => M a (r a x) (r a y)) :=
  let x := here ((A × C) × C)
  ((x.l.l.pair (x.l.seq p)).pair ((x.l.l.pair x.r).seq p)).seq m

def change {M : A → Mat B K} {r : C → B} (m : Scalar M) (p : Expr K r) :
    Scalar (fun a => fun x y => M a (r x) (r y)) :=
  map m (r:=fun _ => r) (p.useRight _)

/-- Reassemble the three arguments after two tag dispatches. -/
def arguments (A B C D : Type) :
    Expr K (fun z : ((((A × B) × B) × C) × D) => ((z.1.1.1.1,z.1.2),z.2)) :=
  let p := here ((((A × B) × B) × C) × D)
  .pair (.pair p.l.l.l.l p.l.r) p.r

def block {M : A → Mat B K} {N : A → Mat C K} (m : Scalar M) (n : Scalar N) :
    Scalar (fun a => blocks (M a) (N a)) := by
  let x := here (K:=K) ((A × (B ⊕ C)) × (B ⊕ C))
  refine .correct (.either x.l.r
    (.either (x.r.useLeft B) ((arguments ..).seq m) (.zero _))
    (.either (x.r.useLeft C) (.zero _) ((arguments ..).seq n))) ?_
  rintro ⟨⟨a,i|i⟩,j|j⟩ <;> rfl

def attach [DecidableEq B] {M : A → Mat B K} (k : Key B) (m : Scalar M) :
    Scalar (fun a => Reduction.Padding.attach (M a)) := by
  let x := here (K:=K) ((A × (B ⊕ B)) × (B ⊕ B))
  let y := here (K:=K) ((((A × (B ⊕ B)) × (B ⊕ B)) × B) × B)
  let eq := y.l.r.eq y.r k
  refine .correct (.either x.l.r
    (.either (x.r.useLeft B) ((arguments ..).seq m) (.branch eq (.one _) (.zero _)))
    (.either (x.r.useLeft B) (.branch eq (.minusOne _) (.zero _)) (.zero _))) ?_
  rintro ⟨⟨a,i|i⟩,j|j⟩ <;> simp [Reduction.Padding.attach]

def unitPair (A : Type) (m : ℕ) : Scalar (fun _ : A => Entry.unitPair (Fin m) K) :=
  attach (.ix m) (blank A _)

def matrix {M : A → Mat B K} (m : Scalar M) (k : Key B) : Expr K M :=
  .table k (.table k m)

end Scalar

namespace Column

open Expr

def read {f : A → B → C} (p : Expr K f) : Column K f :=
  ((here (A × B)).l.seq p).get (here _).r

def map {f : A → B → C} {g : A → D → B} (p : Column K f) (q : Column K g) :
    Column K (fun a i => f a (g a i)) :=
  ((here _).l.pair q).seq p

def change {f : A → B → C} {g : D → B} (p : Column K f) (q : Expr K g) :
    Column K (fun a i => f a (g i)) :=
  map p (g:=fun _ => g) (q.useRight _)

def table {f : A → B → C} (p : Column K f) (k : Key B) : Expr K f := .table k p

end Column
end FastLDMI.Numeric.Entry.Code
