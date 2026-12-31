import NR53.GustProgram
import NR53.SpliceProbeEntry

/-! Recover a single active rank from either the insertion queue or a stable order statistic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

def timestamp (n i t old : ℕ) :=
  2 * (if t < n+2 then (n+1)*t+i else (n+1)*old+n)

def stamp (z : Surface F) (p : Cue.Pool) (i : ℕ) :=
  timestamp (lengthOf z) i (p.2.2.1 i) (whenOn z.2.1.2.1 i)

def virtualOrder (z : Surface F) (p : Cue.Pool) : RankMap :=
  (fun _ => false,stamp z p,(fun _ => 0),fun _ => 0)

theorem fixed_timestamp {n i t b : X → ℕ} (a : Fixed F n) (j : Fixed F i)
    (u : Fixed F t) (l : Fixed F b) :
    Fixed F (fun x => timestamp (n x) (i x) (t x) (b x)) := by
  have e := a.inc (.num 1)
  exact (Fixed.num 2).times (.by_test (u.lt (a.inc (.num 2)))
    ((e.times u).inc j) ((e.times l).inc a))

theorem query_budget {S : I → Surface F} (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) : Budget T :=
  fun i => le_trans (by rw [← Nat.cast_one,Nat.cast_le];unfold queryRate;omega) (e i)

theorem paid_stamp (a : Paid F r S T) (b : Paid F r q T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) :
    Paid F r (fun i => stamp (S i) (q i) (J i)) T := by
  have w := Splice.paid_when a.snd.fst.snd.fst j (fun i => le_trans
    (Nat.cast_le.mpr (by unfold queryRate;omega)) (e i))
  have l := a.snd.fst.fst.fst.fst
  exact ((l.pair j).pair (b.snd.snd.fst.pair w)).thenFixed
    (fixed_timestamp Fixed.left.fst Fixed.left.snd (Fixed.right.fst.get Fixed.left.snd)
      Fixed.right.snd) (query_budget e)

end NR53.Reserve.Strand
