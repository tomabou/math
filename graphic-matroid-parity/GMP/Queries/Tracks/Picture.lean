import GMP.Queries.Tracks.Shape

/-!
# The picture used by every short interval
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

abbrev Sides := ℕ → Bool

def ok (e : Sides) (l : Ledger G) (i : ℕ) (z : Item Badge) :=
  Legal n m (l.tree i) (e z.1) z.2.2.2

def changes (C : ℕ) (l : Ledger G) (i : ℕ) :=
  swapped C (n+1) (2*m+n) (l.pos i) (l.tree i) (l.tree l.time)

def picture (e : Sides) (C : ℕ) : Schedule.Picture Badge (Ledger G) .short :=
  ⟨ok e,fun l i => coordinates (room n m) (l.pos i),changes C⟩

variable {l l' : Ledger G} {e : Sides} {C : ℕ}

theorem spans (l : Ledger G) (hi : i ≤ l.time)
    (valid : Within 2 u.2.2 (room n m)) (cl : u.2.1+1 < L) (big : room n m ≤ L) (c : ℕ) :
    Within 2 (coordinates (room n m) (l.pos i) (c,u)) L := by
  by_cases f : Classes.family c = true
  · simp only [coordinates,f,↓reduceIte]
    exact tag_fits cl
  have off := Bool.eq_false_iff.mpr f
  intro j hj
  have p := tokens_perm (A := l.pos i) off valid
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hj)
  exact ((l.real i hi).ordered.bound (valid _ hz)).trans_le big

theorem laminar (hi : i ≤ l.time) {X : Multiset (Anchor.Entry Badge 1)}
    (live : ∀ j ∈ X, (picture e C).seed l i j) :
    Anchor.Laminar X := by
  constructor
  · intro r hr b
    change (endAt r.2.2 b).1 ≤ (endAt r.2.2 b).2
    rw [(live _ hr).2]
    exact cords_le _ _ _ b
  · intro r hr s hs eq b
    change ¬ Crossing (endAt r.2.2 b) (endAt s.2.2 b)
    obtain ⟨pr,er⟩ := live r hr
    obtain ⟨ps,es⟩ := live s hs
    rw [er,es]
    change Legal n m (l.tree i) (e r.2.1.1) r.2.1.2.2.2 at pr
    change Legal n m (l.tree i) (e s.2.1.1) s.2.1.2.2.2 at ps
    change ¬ Crossing (endAt (coordinates (room n m) (l.pos i) (r.2.1.1,r.2.1.2)) b)
      (endAt (coordinates (room n m) (l.pos i) (s.2.1.1,s.2.1.2)) b)
    rw [eq] at pr ⊢
    exact cords_nested (v := r.2.1.2) (w := s.2.1.2) (l.real i hi) pr ps _ b

def Admitted (l : Ledger G) (e : Sides) (C L : ℕ) (P : Item Badge → Prop) :=
  ∀ z, P z → z.1 < C ∧ z.2.2.1+1 < L ∧ ∀ i ≤ l.time, ok e l i z

theorem view (h : Admitted l e C L P) (hi : i ≤ l.time) (big : room n m ≤ L) :
    Schedule.ViewAt (picture e C) l i C L P :=
  ⟨fun z hz => (h z hz).2.2 i hi,fun z hz => ⟨(h z hz).1,
    spans (u := z.2) l hi ((h z hz).2.2 i hi).1 (h z hz).2.1 big z.1⟩,
    fun _ live => laminar hi live⟩

theorem fixed {ids : Array ℕ} (x : l.Goes l' ids) (hi : i ≤ l.time) :
    (picture e C).seed l' i = (picture e C).seed l i := by
  funext r
  simp only [Schedule.Picture.seed,picture,ok,x.pos i hi,x.tree i hi]

end GMP.Queries.Tracks
