import GMP.Thresholds.Change

/-!
# Comparing at any registered date

Only the ordinary channel needs the linear correction. In the
remaining channel the test compares two fixed shell identifiers.
-/

namespace GMP.Queries.Thresholds

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

variable {U U' : Journal} {K : Book} {read : E → Book}
variable {C : ℕ} {vr : View Bit read} {q : V → Epoch G} {s s' : V}
open Schedule (Picture ViewAt Relevant)


def Represents (T : Cuts) (c L : ℕ) (A : ℕ → ℕ) (w : Signal)
    (P : Item Badge → Prop) (f : Badge → Bit) :=
  if Classes.family c then
    ∀ x, P (c,x) → f x = Tracks.atClass x.2.1 w.1.1 + Tracks.atClass x.2.1 w.1.2
  else
    Lift T c L (fun x => (tokens 2 x.2.2).map A) ((tokens 3 w.2).map A) P f

theorem Represents.acts {T : Cuts} (yes : Represents T c L (l.pos i) w P f)
    (on : Admitted n m C L P) (ok : Tracks.Fits n m L w) :
    Lift T c L ((pair G C H).items (l,U) i c)
      (tokens 3 (Tracks.key (room n m) (l.pos i) c w)) P f := by
  rw [Represents] at yes
  by_cases eq : Classes.family c = true
  · rw [ite_eq_left eq] at yes
    rw [show Tracks.key (room n m) (l.pos i) c w = Tracks.request w.1 from ite_eq_left eq]
    apply Lift.static
    intro j hj
    have same : (pair G C H).items (l,U) i c j = tokens 2 (Tracks.tag j.2.1) := by
      change tokens 2 (Tracks.coordinates (room n m) (l.pos i) (c,j)) = _
      simp [Tracks.coordinates,eq]
    rw [same,Tracks.class_sum]
    exact yes _ hj
  · rw [ite_eq_right eq] at yes
    rw [show Tracks.key (room n m) (l.pos i) c w =
        Tracks.applyRanks (Tracks.rank (room n m) (l.pos i)) 3 w.2 from ite_eq_right eq]
    exact yes.perm (fun j hj => Tracks.tokens_perm (u := j) (Bool.eq_false_iff.mpr eq)
      (on _ hj).2.2) (List.Perm.of_eq (Tracks.apply_valid (d := 3) (y := w.2) ok.2.2))

def AtDate (vr : View Bit read) (p : Source E) (l : Ledger G) (U : Journal)
    (ids : Array ℕ) (y : E) (D : Data) (C H L h c : ℕ) (r : GMP.Panels.Dispatch.Request)
    (P : Item Badge → Prop) (f : Badge → Bit) (i : ℕ) :=
  ∃ z, Port.result ((port p vr).col (((ids,y),D),i,c,r)) ((ids,y),D) z
    ((port p vr).rate h) ∧ Small h 3 (c,z) ∧
    Lift (cuts C H (l,U) i) c L ((pair G C H).items (l,U) i c) (tokens 3 z) P f

theorem reply (vr : View Bit read) (env : l.Sees Q bits D) (fit : bits ≤ h)
    (on : Admitted n m C L P) (big : room n m ≤ L) (small : L ≤ 2^h)
    (lane : c < C) (cc : C ≤ 2^h) (paid : Port.result (p.run (y,c,r)) y w (p.rate h))
    (size : Tracks.Fits n m L w) (hi : i ≤ l.time)
    (hit : Represents (cuts C H (l,U) i) c L (l.pos i) w P f) :
    AtDate vr p l U ids y D C H L h c r P f i :=
  ⟨Tracks.key (room n m) (l.pos i) c w,col vr env fit paid hi,
    ⟨lane.trans_le cc,fun _ hj => (Tracks.fits (l.real i hi) size big _ hj).trans_le small⟩,
    hit.acts on size⟩

end GMP.Queries.Thresholds
