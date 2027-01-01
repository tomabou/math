import RTinyProbe
import UTinyScans

/-!
# Decoding the fixed-size searches

A piece has one padding address and 42 addresses per block. The two
search domains are fixed products of pieces and endpoint indices.
Unpacking them uses widths, quotient and remainder. Reversing the
first search's address order puts the shorter probes first.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe
variable {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]

namespace Width

def piece (hI : Width γ I) : Width γ (fun w => Piece (I w)) := by
  have one : Width γ (fun _ => Fin 1) := Num.lit 1
  have grid : Width γ (fun _ => Fin 42) := Num.lit 42
  exact one.sum (hI.prod grid)

def three (hI : Width γ I) : Width γ (fun w => Three (I w)) :=
  hI.piece.prod (hI.piece.prod hI.piece)

def five (hI : Width γ I) : Width γ (fun w => Five (I w)) :=
  hI.piece.prod (hI.piece.prod hI.three)

def directed (hI : Width γ I) : Width γ (fun w => Directed (I w)) :=
  hI.prod (hI.prod hI.three)

end Width

/-- The scalar scan uses a different addressing instance, with identical width. -/
abbrev PaddedIndex (γ : Env E) {I : E → Type} [∀ w, Ix (I w)]
    (a : ∀ w, Five (I w)) :=
  @Index E γ (fun w => Five (I w)) (fun w => paddingFirst (Five (I w))) a

def Width.padded (hI : Width γ I) :
    @Width E γ (fun w => Five (I w)) (fun w => paddingFirst (Five (I w))) := hI.five

def PaddedIndex.sub {D : Type} {δ : Env D} {σ : D → E} {a : ∀ w, Five (I w)}
    (ha : PaddedIndex γ a) (s : Pull γ δ σ) : PaddedIndex δ (fun w => a (σ w)) :=
  Num.sub ha s

def Index.unpad {a : ∀ w, Five (I w)} (ha : PaddedIndex γ a) (hI : Width γ I) :
    Index γ a := by
  refine (Num.minus hI.five (Num.succ ha)).congr ?_
  intro w
  let i := Ix.equiv (a w)
  change Word.num i.rev.rev.val = Word.num i.val
  rw [Fin.rev_rev]

def Index.pad {a : ∀ w, Five (I w)} (ha : Index γ a) (hI : Width γ I) :
    PaddedIndex γ a := Num.minus hI.five (Num.succ ha)

variable [∀ w, DecidableEq (I w)]

def Index.triple {a : ∀ w, Three (I w)} (ha : Index γ a) (hI : Width γ I) :
    Probe γ (fun w => ShortProbe.triple (a w)) := by
  have p := hI.piece
  have x := ha.fst (p.prod p)
  have y := (ha.snd (p.prod p)).fst p
  have z := (ha.snd (p.prod p)).snd p
  exact (((Probe.nil.prepend z).prepend y).prepend x)

def Index.quint {a : ∀ w, Five (I w)} (ha : Index γ a) (hI : Width γ I) :
    Probe γ (fun w => ShortProbe.quint (a w)) := by
  have p := hI.piece.prod hI.three
  have x := ha.fst p
  have y := (ha.snd p).fst hI.three
  have z := (ha.snd p).snd hI.three
  exact ((z.triple hI).prepend y).prepend x

def Index.directed {a : ∀ w, Directed (I w)} (ha : Index γ a) (hI : Width γ I) :
    Index γ (fun w => (a w).1) × Index γ (fun w => (a w).2.1) ×
      Probe γ (fun w => ShortProbe.triple (a w).2.2) := by
  have h := hI.prod hI.three
  exact ⟨ha.fst h,(ha.snd h).fst hI.three,((ha.snd h).snd hI.three).triple hI⟩

def PaddedIndex.quint {a : ∀ w, Five (I w)} (ha : PaddedIndex γ a) (hI : Width γ I) :
    Probe γ (fun w => ShortProbe.quint (a w)) := (Index.unpad ha hI).quint hI

def Probe.endpoints {l : ∀ w, List (Pair (I w))} (h : Probe γ l)
    {i j : ∀ w, I w} (hi : Index γ i) (hj : Index γ j) :
    Nodes γ (fun w => i w :: j w :: ShortProbe.nodes (l w)) :=
  (h.nodes.cons hj).cons hi

end SymbolicRank.Indexed
