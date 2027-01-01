import FastLDMI.Maintain.Row

/-!
# The first stage of a simultaneous update

The new root names use the old hub for pins. A branch whose length
has just reached zero remains present until the second stage.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V U K : Type} [Field K] [DecidableEq V] [Fintype V]
  [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L M N : Matrix V V K} {q : V → ℤ} {e : U → V}
  {x : Store V K} {u : ℤ} {d : Decision V K}

def Group (d : Decision V K) (h i : V) := d.group i = h
def All (i : V) := True

def rename (x : Store V K) (d : Decision V K) (i : V) :=
  if d.mode i = .full then d.group i else x.m i

def Many (x : Store V K) (d : Decision V K) (h : V) :=
  ∃ i, d.group i = h ∧ x.m i ≠ x.m h

def revise (mate : V → V) (x : Store V K) (d : Decision V K) : Matrix V V K :=
  Matrix.of fun i j => match x.nodes (x.m i) with
  | .pair R _ => if x.m i = i then R i j + d.row (mate i) * R (mate i) j else R i j
  | _ => 0

def longer (f : V → K) (u : ℤ) (R : Matrix V V K) (h : V) : Twig V K → Twig V K
  | .point => .point
  | .pair _ J => .pair R J
  | .fork l g y a => .fork (l+u) (combine h g f) y a

def shorter (u : ℤ) : Twig V K → Twig V K
  | .fork l g y a => .fork (l + -u) g y a
  | w => w

def replace (mate : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) (i : V) : Twig V K := by
  classical
  exact match d.mode i with
  | .off => x.nodes i
  | .pin => shorter u (x.nodes i)
  | .full => if Many x d i then .fork u d.row x.toBed x.nodes
      else longer d.row u (revise mate x d) i (x.nodes i)

def stage (mate : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) : Store V K :=
  ⟨⟨rename x d,d.next x.m x.q u,d.outer x.B⟩,replace mate x d u⟩

structure Stride (x : Store V K) (d : Decision V K) (u : ℤ) : Prop where
  positive : 0 < u
  price : Respects (-(d.next x.m x.q u)) (d.next x.m x.q u) (d.outer x.B)
  length : ∀ i l g y a, x.nodes (x.m i) = .fork l g y a → d.mode i = .pin → u ≤ l

structure Change (P : Input V K) (x : Store V K) (L : Matrix V V K)
    (d : Decision V K) (u : ℤ) : Prop where
  old : Forest P All x L
  alt : Alt P.mat
  time : Stride x d u
  plan : ∃ t c, Plan x.m x.B t x.q c d
  point : ∀ ⦃i⦄, (∀ j, x.m j = x.m i → j = i) → ∀ j, d.group i = d.group j → j = i

/-- The two possibilities at the temporary frontier. -/
inductive Tip (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L : Matrix V V K) : Twig V K → Prop
  | closed {w} (t : Real P C h q L w) : Tip P C h q L w
  | expired {f : V → K} {y : Store V K} {M : Matrix V V K}
      (low : Forest P C y M) (unit : f h = 1)
      (allowed : ∀ i, C i → f i ≠ 0 → q h ≤ q i)
      (same : ∀ i, C i → q i = y.q i)
      (map : Retouch C h f L M) : Tip P C h q L (.fork 0 f y.toBed y.nodes)

structure Pending (P : Input V K) (x : Store V K) (L : Matrix V V K) : Prop where
  fixed : ∀ i, x.m (x.m i) = x.m i
  parts : ∀ h, x.m h = h → Tip P (fun i => x.m i = h) h x.q L (x.nodes h)
  block : LocalTo x.m L
  unit : IsUnit L.det
  contact : x.B = exterior x.m L P.mat
  price : Respects (-x.q) x.q x.B

end
end FastLDMI.Arbor
