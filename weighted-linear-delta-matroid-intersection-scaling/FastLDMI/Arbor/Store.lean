import FastLDMI.Arbor.Cell
import FastLDMI.Arbor.Tile

/-!
# The persistent price-forest interface

A branch stores references to the arrays just below it. Different
disjoint branches can share one snapshot. Fields off the domain of a
record are never constrained. The matrices L in the semantic predicates
are witnesses, not part of the store.
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section

variable {V U K : Type} [Field K] [DecidableEq V] (P : Input V K) (C : V → Prop) (h : V)
  (q : V → ℤ) (L : Matrix V V K) (x : Bed V K)

def region (C : V → Prop) (m : V → V) (h : V) (i : V) := C i ∧ m i = h

/-- The exposed semantics of one component. -/
structure Face : Prop where
  center : C h
  mate : ∀ i, C i → C (P.mate i)
  isolated : ∀ i, C i → P.mate i = i → ∀ j, C j → i = j
  parity : ∀ i, C i → q h % 2 = q i % 2
  point : P.mate h = h → L h h = 1
  unit : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → IsUnit (L.submatrix e e).det
  good : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h → (P.tile e q L).Good k

/-- One layer of a forest, including the cross-child formula. -/
structure Surface (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K) : Prop where
  fixed : ∀ i, C i → x.m (x.m i) = x.m i
  faces : ∀ i, C i → Face P (region C x.m (x.m i)) (x.m i) x.q L
  block : ∀ i j, C i → C j → L i j ≠ 0 → x.m i = x.m j
  price : ∀ i j, C i → C j → x.B i j ≠ 0 → -x.q i ≤ x.q j
  contact : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → x.B.submatrix e e =
      exterior (x.m ∘ e) (L.submatrix e e) (P.mat.submatrix e e)

structure OrdinaryPoint (P : Input V K) (C : V → Prop) (h : V) (L : Matrix V V K) :
    Prop where
  singleton : ∀ i, C i ↔ i = h
  fixed : P.mate h = h
  read : L h h = 1

structure Pair (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L R J : Matrix V V K) : Prop where
  two : ∀ i, C i ↔ i = h ∨ i = P.mate h
  ne : h ≠ P.mate h
  returnTo : P.mate (P.mate h) = h
  parity : q h % 2 = q (P.mate h) % 2
  amount : q h + q (P.mate h) = P.pay h + P.pay (P.mate h)
  read : ∀ i j, C i → C j → L i j = R i j
  unit : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → IsUnit (L.submatrix e e).det
  contact : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → J.submatrix e e = Table.inBasis (L.submatrix e e) (-(P.mat.submatrix e e))
  price : ∀ i j, C i → C j → J i j ≠ 0 → -q i ≤ q j

structure Branch (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (l : ℤ) (f : V → K) (x : Bed V K) (M : Matrix V V K) : Prop where
  low : Surface P C x M
  positive : 0 < l
  center : C h
  split : ∃ i, C i ∧ x.m i ≠ x.m h
  ordinary : ∀ i, C i → P.mate i ≠ i
  parity : ∀ i, C i → x.q h % 2 = x.q i % 2
  ready : f h = 1 ∧ ∀ i, C i → f i ≠ 0 → x.q h ≤ x.q i
  prices : ∀ i, C i → q i = if i = h then x.q i + l else x.q i - l
  map : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h →
      L.submatrix e e = fan k (f ∘ e) * M.submatrix e e
  base : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → (P.tile e x.q L).Ordinary
  top : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h → (P.tile e q L).Good k

inductive Real (P : Input V K) : (V → Prop) → V → (V → ℤ) → Matrix V V K → Twig V K → Prop
  | point {C h q L} (u : OrdinaryPoint P C h L) : Real P C h q L .point
  | pair {C h q L R J} (u : Pair P C h q L R J) : Real P C h q L (.pair R J)
  | fork {C h q L l f x M a} (u : Branch P C h q L l f x M)
      (children : ∀ i, C i → Real P (region C x.m (x.m i)) (x.m i) x.q M (a (x.m i))) :
      Real P C h q L (.fork l f x a)

structure Forest (P : Input V K) (C : V → Prop) (x : Store V K) (L : Matrix V V K) : Prop
    extends Surface P C x.toBed L where
  stored : ∀ i, C i → Real P (region C x.m (x.m i)) (x.m i) x.q L (x.nodes (x.m i))

end
end FastLDMI.Arbor
