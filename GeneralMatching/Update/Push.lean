import GeneralMatching.Update.Multipliers

/-!
補題 5。親からの不足量を各子へ渡す。まず兄弟に共通の上界で切り詰める。
この操作は道上の減少を小さくせず、減少総量を増やさない。
最適性から総量は等しくなる。
-/
namespace GM.Move
open Finset
noncomputable section

def total (F : Tree) (r : ℕ → Money) (i : ℕ) := ∑ j ∈ F.D i, r j
def prior (F : Tree) (p : ℕ → Money) (i : ℕ) := F.height p i - p i
def gap (F : Tree) (y r : ℕ → Money) := prior F (fun i => y i - r i)
def leftOver (s h : Money) := max 0 (s-h)
def rest (F : Tree) (y r : ℕ → Money) (i : ℕ) := leftOver (total F r i) (gap F y r i)
def push (F : Tree) (y r : ℕ → Money) (i : ℕ) :=
  if i ∈ F.leaves then rest F y r i else min (y i) (rest F y r i)

variable {F : Tree} {G : Network} {c y r b : ℕ → Money} {i j : ℕ}

theorem prior_root (p : ℕ → Money) (hi : i ∈ F.R) : prior F p i = 0 := by
  rw [prior,Tree.height_root p hi,sub_self]

theorem prior_eq (F : Tree) (p : ℕ → Money) (i : ℕ) : prior F p i + p i = F.height p i :=
  sub_add_cancel ..

theorem prior_child (p : ℕ → Money) (hi : i ∈ F.I) (hj : j ∈ F.C i) :
    prior F p j = F.height p i := by
  rw [prior,Tree.height_child p hi hj,add_sub_cancel_right]

theorem gap_root (y r : ℕ → Money) (hi : i ∈ F.R) : gap F y r i = 0 := prior_root _ hi

theorem gap_child (y r : ℕ → Money) (hi : i ∈ F.I) (hj : j ∈ F.C i) :
    gap F y r j = gap F y r i + (y i-r i) := by
  unfold gap
  rw [prior_child _ hi hj,prior_eq]

theorem total_down (r : ℕ → Money) (hi : i ∈ F.I) :
    total F r i = r i + ∑ j ∈ F.C i, total F r j := Tree.sum_down r hi

theorem total_leaf (r : ℕ → Money) (hi : i ∈ F.leaves) : total F r i = r i := by
  rw [total,Tree.leaf_set hi,sum_singleton]

theorem branch_of_kid (hi : i ∈ F.I) (hj : j ∈ F.C i) : i ∈ F.branch :=
  Tree.mem_branch.mpr ⟨hi,fun hl => notMem_empty j (by rw [←(Tree.mem_leaf.mp hl).2]; exact hj)⟩

theorem total_pos (d : ∀ i ∈ F.I, 0 ≤ r i) (hi : i ∈ F.I) : 0 ≤ total F r i :=
  sum_nonneg fun _ hv => d _ (F.sub _ hi hv)

theorem total_kid (d : ∀ i ∈ F.I, 0 ≤ r i) (hi : i ∈ F.I) (hj : j ∈ F.C i) :
    total F r j ≤ ∑ a ∈ F.C i, total F r a :=
  single_le_sum (fun _ ha => total_pos d (F.kids _ hi ha)) hj

theorem leftOver_pos (s h : Money) : 0 ≤ leftOver s h := le_max_left ..

theorem leftOver_zero {s h : Money} (e : s ≤ h) : leftOver s h = 0 :=
  max_eq_left (sub_nonpos.mpr e)

theorem leftOver_eq {s h : Money} (e : h ≤ s) : leftOver s h = s-h :=
  max_eq_right (sub_nonneg.mpr e)

theorem leftOver_subadd {a b h : Money} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    leftOver a h + leftOver b h ≤ leftOver (a+b) h := by
  rcases le_total a h with e|e
  · rw [leftOver_zero e,zero_add]
    exact max_le_max le_rfl (sub_le_sub_right (le_add_of_nonneg_left ha) h)
  rw [leftOver_eq e,leftOver_eq (e.trans (le_add_of_nonneg_right hb))]
  rcases le_total b h with f|f
  · rw [leftOver_zero f,add_zero]
    exact sub_le_sub_right (le_add_of_nonneg_right hb) _
  rw [leftOver_eq f,add_comm a b,add_sub_assoc b a,add_comm b]
  exact add_le_add le_rfl (sub_le_self _ hh)

theorem leftOver_sum {S : Nodes} {s : ℕ → Money} {h : Money} (hh : 0 ≤ h)
    (hs : ∀ i ∈ S, 0 ≤ s i) : ∑ i ∈ S, leftOver (s i) h ≤ leftOver (∑ i ∈ S, s i) h := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using leftOver_pos 0 h
  | @insert i S hi ih =>
    have sub := fun j (hj : j ∈ S) => hs j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih sub)).trans
      (leftOver_subadd (hs _ (mem_insert_self ..)) (sum_nonneg sub) hh)

theorem divvy {y : Money} (s h : Money) (hy : 0 ≤ y) :
    min y (leftOver s h) + leftOver s (h+y) = leftOver s h := by
  rcases le_total s h with hs|hs
  · rw [leftOver_zero hs,leftOver_zero (hs.trans (le_add_of_nonneg_right hy)),
      min_eq_right hy,add_zero]
  rw [leftOver_eq hs]
  rcases le_total s (h+y) with he|he
  · have t : s-h ≤ y := sub_le_iff_le_add.mpr (he.trans_eq (add_comm ..))
    rw [min_eq_right t,leftOver_zero he,add_zero]
  · have t : y ≤ s-h := le_sub_iff_add_le.mpr ((add_comm ..).trans_le he)
    rw [min_eq_left t,leftOver_eq he]; abel

theorem share (s h : Money) : min s h + leftOver s h = s := by
  rcases le_total s h with t|t
  · rw [min_eq_left t,leftOver_zero t,add_zero]
  · rw [min_eq_right t,leftOver_eq t,add_sub_cancel]

theorem saved {y : Money} (s h : Money) (hy : 0 ≤ y) :
    min s h + min y (leftOver s h) = min s (h+y) := by
  apply add_right_cancel (b:=leftOver s (h+y))
  rw [add_assoc,divvy s h hy,share,share]

end
end GM.Move
