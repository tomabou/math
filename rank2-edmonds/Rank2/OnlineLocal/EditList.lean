import Rank2.OnlineLocal.EditIndex
import Rank2.Online.Descend

/-! One edit to a real slot reaches a leaf flag.  The iterator
therefore has enough credit for each frame even when the fill
itself is just a projection. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online Keys.Tree
variable {m n d a c : ℕ} {W : Wire} {i : Line m} {t : Keys.Tree (Line m)}
  {p : Line m → Code W (Point n)}

theorem edit_floor (e : Fast.Labels d n) (hi : i ∈ t.keys) :
    EC.Pays (edit e i t) 1 := by
  induction t with
  | null => simp [keys] at hi
  | leaf j =>
    rw [edit,ite_eq_left (show i=j by simpa [keys] using hi)]
    apply EC.Pays.right
    intro K _ _ h x; exact le_rfl
  | fork l r il ir =>
    rw [keys] at hi
    rw [edit,ite_eq_left hi]
    apply EC.Pays.first
    apply EC.Pays.right
    rcases Finset.mem_union.mp hi with h|h
    · exact ((il h).last _).left _
    · exact ((ir h).last _).right

def rate (m : ℕ) := 7 * price (2*m)

def change (e : Tagger d n) (i : Line m) :
    EC (edit e.labels.spec i (tree m)) 2048 (rate m) := by
  let r := (root m).val
  have he : r.1 = levels m := by simp [r,root_value]
  have hs : r.2 = 2^r.1 := by simp [r,root_value]
  change EC (edit e.labels.spec i (part m (levels m) 0)) 2048 _
  rw [←he]
  exact (EC.charge _ (root_cost m) (editWalk e i r.1 0 r.2 hs)).pad
    (by rw [he];unfold rate price;have := height m;omega)

noncomputable def one (e : Fast.Labels d n) (p : Line m → Code W (Point n)) (i : Line m) :
    Code (Edit d n W (tree m)) (Edit d n W (tree m)) :=
  .pair .fst (.seq (feed d (tree m) (p i)) (edit e i (tree m)))

theorem loop_eq (e : Fast.Labels d n) (l : List (Line m)) :
    edits e (tree m) p l = Code.loop (one e p) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Code.loop,edits,ih];rfl

theorem one_floor (e : Fast.Labels d n) (i : Line m) : EC.Pays (one e p i) 1 :=
  (EC.Pays.last (edit_floor e (show i ∈ (tree m).keys by rw [(built m).2.1];simp)) _).right

@[macro_inline] def body (e : Tagger d n) (f : ∀ i, EC (p i) c a) (hc : 2048 ≤ c) (i : Line m) :
    EC (one e.labels.spec p i) c (a+rate m+32) :=
  (EC.pair .fst (.seq (.pair (.pair (.seq .fst .fst)
    (.seq (.seq .fst .snd) (f i))) .snd) ((change e i).mono hc le_rfl))).pad (by omega)

@[macro_inline] def script (e : Tagger d n) (f : ∀ i, EC (p i) c a) (hc : 2048 ≤ c)
    (l : List (Line m)) :
    EC (edits e.labels.spec (tree m) p l) (c + (a+rate m+33)) 1 := by
  rw [loop_eq]
  exact (EC.loop (p:=one e.labels.spec p) (fun i => body e f hc i) l).transfer
    (EC.Pays.loop (one_floor e.labels.spec) l) (by omega)
    (by rw [Nat.add_sub_cancel_left,Nat.mul_comm])

end Rank2.OnlineLocal.Block
