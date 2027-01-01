import FastLDMI.Ford.Winner

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}


/-- A formal site for the answer associated with an entire suffix. -/
def full (s : Finset V) (f : V → K) (p : V) : Site V K := ⟨s,p,f⟩

structure Bridge (C : Context U V K) (s : Finset V) (f : V → K) (A : Site V K)
    (t : Finset V) (z : Bool) : Prop extends Step C.hub C.form s f A t where
  trek : ∃ P w, Trek C.hub C.form s f (A :: P) w
  crown : Crown C.hub C.star C.arms
  marks : ∀ i ∈ C.arms, i ∈ C.star
  yes : z = true → C.star ⊆ A.zone
  no : z = false → Disjoint A.zone C.star

def Tail (C : Context U V K) (f : V → K) (A : Site V K) (t a : Finset V) :=
  Ford.End C.star C.arms C.hub C.form t f (C.form A.pivot) a

def extend (a : Finset V) (e : Ink U V K) : Ink U V K := {e with pick := e.pick ∪ a}

def weave (z : Bool) (a : Finset V) (L M : Ledger U V K) : Ledger U V K :=
  ⟨L.entries.map (extend a) ++ M.entries,
    if z then L.rods else M.rods,if z then L.roots else M.roots⟩

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}

namespace Bridge
include w

theorem outside (b : z = true) : Disjoint t C.star :=
  w.split.disjoint.symm.mono_right (w.yes b)

include h

theorem present (q : occurs L.entries i) : z = true := by
  have e := h.named _ q
  exact Bool.eq_true_of_not_eq_false fun b =>
    disjoint_left.mp (w.no b) e.2.2.2 (w.marks _ e.1)

omit h
include k

theorem later (q : occurs M.entries i) : z = false := by
  have e := k.named _ q
  exact Bool.eq_false_iff.mpr fun b =>
    disjoint_left.mp (w.outside b) e.2.2.2 (w.marks _ e.1)
end Bridge


end
end FastLDMI.Weir
