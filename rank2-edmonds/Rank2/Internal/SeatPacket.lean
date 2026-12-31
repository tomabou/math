import Rank2.Internal.SeatBatch

/-!
# A request with a retained union

The running history needs both the complete new layout and the
subunion of the present strip with the incoming sites. Form this
subunion first, in a separate array, charging duplicate elimination.
Read back the occupied tags and use this set to build the larger
layout. Both labels are retained for the next history update.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}


def sites (s : Layout m q) (l : List (Fin q)) : Area m :=
  Finset.univ.filter fun i => ∃ j ∈ l, s.slot j = some i

theorem sites_vacant (he : s.slot j = none) (l : List (Fin q)) :
    sites s (j::l) = sites s l := by
  ext i;simp [sites,he]

theorem sites_used (he : s.slot j = some i) (l : List (Fin q)) :
    sites s (j::l) = insert i (sites s l) := by
  ext r;simp [sites,he,eq_comm]

def inspect (s : Layout m q) : List (Fin q) → Flow (Tape q) (Tape q) (Area m)
  | [] => ret ∅
  | j::l =>
    let p := inspect s l
    test (.le (read j) (.number 0)) p (match s.slot j with
      | none => p
      | some i => p.map (insert i))

theorem inspect_ok (g : Gauge K) (s : Layout m q) (l : List (Fin q)) :
    Holds (inspect s l) (height g) (tape s) (tape s) (sites s l) (5*l.length) 0 := by
  induction l with
  | nil =>
    have he : sites s [] = ∅ := by ext i;simp [sites]
    rw [he]
    exact ret_spec ..
  | cons j l ih =>
    have ht := (read_ok g s j).le (Cost.number g _ 0)
    rw [inspect,List.length_cons]
    cases he : s.slot j with
    | none =>
      rw [sites_vacant he]
      exact (test_yes (ht.flag true (by simp [he,tag])).run ih).weaken (by omega) le_rfl
    | some i =>
      rw [sites_used he]
      exact (test_no (ht.flag false (by simp [he,tag])).run
        (ih.map (insert i))).weaken (by omega) le_rfl

def gather (n : ℕ) (B C : Area m) : Flow W W (Area m) :=
  let s := empty m n
  ((enqueue s B).bind fun y =>
    (enqueue y C).bind fun z => inspect z (List.finRange n)).runOn (begin s)

def gatherW (n : ℕ) := 3*n + time n n + time n n + 5*n

variable {A B C : Area m}

theorem gather_ok (g : Gauge K) (x : W K) (h : (B ∪ C).card ≤ n) :
    Holds (gather n B C) (height g) x x (B ∪ C) (gatherW n) 0 := by
  let s := empty m n
  let y := fill s B
  let z := fill y C
  have hs : s.area = ∅ := empty_area ..
  have hb := (Finset.card_le_card Finset.subset_union_left).trans h
  have hc := (Finset.card_le_card Finset.subset_union_right).trans h
  have hy : y.area = B := by
    simpa only [hs,Finset.empty_union] using
      (fill_ok (s:=s) (S:=B) (by rwa [hs,Finset.empty_union])).2
  have hz : z.area = B ∪ C := by
    simpa only [hy] using (fill_ok (s:=y) (S:=C) (by rwa [hy])).2
  have hu := inspect_ok g z (List.finRange n)
  have he : sites z (List.finRange n) = z.area := by ext i;simp [sites]
  rw [he,hz,List.length_finRange] at hu
  exact (((enqueue_ok g s hb).bind ((enqueue_ok g y hc).bind hu)).runOn
    (begin_ok g x s).run).weaken (by unfold gatherW;omega) le_rfl

def pack (s : Layout m q) (A B C : Area m) := fill (fill s A) (B ∪ C)

theorem pack_ok (h : (s.area ∪ (A ∪ (B ∪ C))).card ≤ q) :
    s.Extends (pack s A B C) ∧ (pack s A B C).area = s.area ∪ (A ∪ (B ∪ C)) := by
  rw [←Finset.union_assoc] at h ⊢
  have hx := fill_ok (s:=s) (S:=A) ((Finset.card_le_card Finset.subset_union_left).trans h)
  rw [←hx.2] at h ⊢
  have hy := fill_ok h
  exact ⟨Extends.trans (t:=fill s A) hx.1 hy.1,hy.2⟩

def deliver (n : ℕ) (s : Layout m q) (A B C : Area m) :
    Flow W W (Layout m q × Area m) :=
  (gather n B C).bind fun U =>
    (((enqueue s A).bind fun t => enqueue t U).runOn (begin s)).map fun v => (v,U)

def fee (q n : ℕ) := gatherW n + (3*q + (time q n + time q n))

theorem deliver_ok (g : Gauge K) (x : W K) (s : Layout m q)
    (ha : A.card ≤ n) (hb : (B ∪ C).card ≤ n) :
    Holds (deliver n s A B C) (height g) x x (pack s A B C,B ∪ C) (fee q n) 0 :=
  (gather_ok g x hb).bind
    ((((enqueue_ok g s ha).bind (enqueue_ok g (fill s A) hb)).runOn
      (begin_ok g x s).run).map fun v => (v,B ∪ C))

end Rank2.Local.Layout.Seat
