import FastLDMI.Arms.Restore.Lost

/-! # Input and output conditions for the table restart -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}


variable {P : Finset I} {N : Finset V} {R : I → Finset V}


def keep (A : I → Site V K) (P : Finset I) := P.biUnion (fun i => (A i).zone)

def rows (A : I → Site V K) (P : Finset I) (N : Finset V) :=
  N ∪ P.image (fun i => (A i).pivot)

def Surveyed (h : V → V) (C : Matrix V V K) (D : Finset V)
    (X : Site V K) (f : V → K) (R : Finset V) :=
  ∃ (H : Type) (Y : H → Site V K) (Q : Finset H),
    Survey h C (X.zone \ D) f Y Q ∧ Remainder X D Y Q R

/-- P enumerates the live unused sites. N comprises the remaining
terminal coordinates. R gives the unreached residue of every used site. -/
structure Restart (h : V → V) (B C : Matrix V V K) (S D F U : Finset V)
    (A : I → Site V K) (T M P : Finset I) (N : Finset V) (R : I → Finset V) : Prop where
  cut : Cut h B S D F U A T M
  project : Projection B C D (heads B D U A M)
  clean : Clean h C (S \ D)
  terminals : Disjoint N (S \ D)
  live : P ⊆ T \ M
  unused : ∀ i ∈ T, i ∉ M → (A i).Active h C
  dead : ∀ i ∈ T, i ∉ P → i ∉ M → ∀ l ∈ rows A P N, (A i).off (C l)
  strict : ∀ i ∈ M, ∀ l ∈ rows A P N,
    Blocked h B D (A i) (selected D (A i)) (restore C D l)
  loaded : ∀ i ∈ M,
    Surveyed h C D (A i) (wire B (A i) (selected D (A i))) (R i)

structure Restarted (h : V → V) (C : Matrix V V K) (S D : Finset V)
    (A : I → Site V K) (M P : Finset I) (N : Finset V) (R : I → Finset V) : Prop where
  safe : ∀ q ⊆ S \ D, Whole h q → ∀ t ⊆ N, Reg C (q ∪ t) →
    q ⊆ keep A P ∪ M.biUnion R
  sub : keep A P ∪ M.biUnion R ⊆ S \ D
  small : ∀ i ∈ M, R i ⊂ (A i).zone
  clean : ∀ i ∈ M, Clean h C (R i)
  independent : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Cross C (R i) (R j) 0 0
  join : ∀ i ∈ P, ∀ j ∈ M, Cross C (A i).zone (R j) (A i).normal (C (A i).pivot)

def residue (R : I → Finset V) (M : Finset I) (i : I) :=
  if i ∈ M then R i else ∅

def Removed (h : V → V) (B C : Matrix V V K) (D U : Finset V)
    (A : I → Site V K) (T M P : Finset I) (N : Finset V) (R : I → Finset V)
    (Z : I → Finset (Site V K)) :=
  ∀ i ∈ T \ P,
    Lost h B C D (heads B D U A M) (A i) (selected D (A i))
      (direction B D A M i) (rows A P N) (residue R M i) (Z i)

namespace Restart

variable (p : Restart h B C S D F U A T M P N R)
include p

theorem pool : ∃ Z, Removed h B C D U A T M P N R Z := by
  classical
  have one (i) : ∃ Z, i ∈ T \ P →
      Lost h B C D (heads B D U A M) (A i) (selected D (A i))
        (direction B D A M i) (rows A P N) (residue R M i) Z := by
    by_cases m : i ∈ T \ P
    · obtain ⟨v,y⟩ := mem_sdiff.mp m
      by_cases n : i ∈ M
      · obtain ⟨H,Y,Q,k,l⟩ := p.loaded _ n
        have g : Reentry h B C D (heads B D U A M) (A i) (selected D (A i))
            (direction B D A M i) Y Q :=
          ⟨p.cut.stage v,p.cut.used _ n,if_pos n,by simpa [direction,n] using k⟩
        obtain ⟨Z,z⟩ := g.local_loss p.project (p.strict _ n) l
        exact ⟨Z,fun _ => by simpa [residue,n] using z⟩
      have z := (p.cut.old v n).dead (p.unused _ v n) (p.dead _ v y n)
      exact ⟨_,fun _ => by simpa [residue,direction,n,p.cut.vanished v n] using z⟩
    exact ⟨∅,fun y => (m y).elim⟩
  choose Z e using one
  exact ⟨Z,e⟩

end Restart
end FastLDMI.Arms.Restore
