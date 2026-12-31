import Rank2.Internal.PeelEdit

/-! Tables and registers of the matching scan. A score stores a
degree and the sum of the remaining incident row numbers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal

abbrev Status (n : ℕ) :=
  Both (Rank2.Mask n) (Both (Rank2.Mask n) (Arrows n))
abbrev Ledger (n : ℕ) := Both (Status n) (Score n)
abbrev Cursor (n : ℕ) := Both Index (Both Flag (Vertex n))
abbrev File (n : ℕ) := Both (Ledger n) (Cursor n)
abbrev Desk (n : ℕ) := Both (Network n) (File n)

variable {n : ℕ} {K : Type} [Field K] {g : Gauge K} {i j r : Fin n} {G : Graph n}
    {s : Lane n} {x : State n}

def status (s : Lane n) : Status n K := (s.cols,s.rows,s.answer)

def ledger (G : Graph n) (s : Lane n) : Ledger n K := (status s,report G s)

def file (G : Graph n) (x : State n) : File n K :=
  (ledger G x.lane,x.time,x.busy,x.pos)

theorem ledger_low (g : Gauge K) (G : Graph n) (s : Lane n) :
    Low g 0 (Ledger n) (ledger G s) :=
  ⟨⟨fun _ => trivial,fun _ => trivial,fun _ => trivial⟩,scores_low g (report G s)⟩

theorem file_low (g : Gauge K) (G : Graph n) (x : State n) :
    Low g 0 (File n) (file G x) :=
  ⟨ledger_low ..,trivial,trivial,trivial⟩

variable [DecidableEq K] {A : Wire} {a : A K} {u v w : ℕ}
    {I R : Code A (Vertex n)} {B : Code A (Network n)}
    {D : Code A (Ledger n)} {P : Code A (Status n)}

def stale (D : Code A (Ledger n)) (I : Code A (Vertex n)) :=
  let degree := ((D.seq .snd).read I).seq .fst
  Frag.both (((D.seq .fst).seq .fst).read I)
    (Frag.both (.le degree (.number 1)) (.le (.number 1) degree))

theorem stale_ok (hd : Cost g D a (ledger G s) w 0)
    (hi : Cost g I a i u 0) :
    Tests g (stale D I) a (s.Forced G i) (3*w+3*u+11) 0 := by
  have h := (hd.right.read hi).left
  have h₁ := Cost.number (A := A) g a 1
  have ht := (Tests.make (hd.left.left.read hi) Iff.rfl).both
    ((h.le h₁).both (h₁.le h))
  rw [← le_antisymm_iff] at ht
  exact ht.weaken (by omega) le_rfl

def other (B : Code A (Network n)) (I R : Code A (Vertex n)) :=
  let l := (B.seq .fst).read R
  Code.cond (same l I) ((B.seq .snd).read R) l

theorem other_ok (hb : Cost g B a (network G) 0 0)
    (hi : Cost g I a i u 0) (hr : Cost g R a r v 0) :
    Cost g (other B I R) a (G.other i r) (2*u+3*v+12) 0 := by
  have ht := same_ok (hb.left.read hr) hi
  unfold other Graph.other
  by_cases he : G.left r = i
  · rw [ite_eq_left he]
    exact (ht.pos he (hb.right.read hr)).weaken (by omega) le_rfl
  rw [ite_eq_right he]
  exact (ht.neg he (hb.left.read hr)).weaken (by omega) le_rfl

def remove (P : Code A (Status n)) (I R : Code A (Vertex n)) :=
  Code.pair ((P.seq .fst).write I (.flag false))
    (.pair (((P.seq .snd).seq .fst).write R (.flag false))
      (((P.seq .snd).seq .snd).write I R))

theorem remove_ok (hp : Cost g P a (status s) 0 0)
    (hi : Cost g I a i u 0) (hr : Cost g R a r v 0) :
    Cost g (remove P I R) a (status (s.drop i r)) (2*u+2*v+5) 0 := by
  have hf := Cost.flag (A := A) g a false
  exact ((hp.left.set hi hf).pair
    ((hp.right.left.set hr hf).pair (hp.right.right.set hi hr))).weaken (by omega) le_rfl

def assign (B : Code A (Network n)) (D : Code A (Ledger n))
    (I R : Code A (Vertex n)) :=
  (remove (D.seq .fst) I R).pair (changeRow false B R (D.seq .snd))

theorem assign_ok (hb : Cost g B a (network G) 0 0)
    (hd : Cost g D a (ledger G s) 0 0) (hi : Cost g I a i u 0)
    (hr : Cost g R a r v 0) (ht : s.rows r = true) :
    Cost g (assign B D I R) a (ledger G (s.drop i r)) (2*u+22*v+58) 0 := by
  unfold ledger
  rw [report_drop ht]
  exact ((remove_ok hd.left hi hr).pair (changeRow_ok false hb hr hd.right)).weaken
    (by omega) le_rfl

end Rank2.Peel.Machine
