import NR53.StripService
import NR53.Magnitude
import NR53.MarkTops
import NR53.SumCode

/-! Postordered laminar masks. The last ancestor in the same binary size class is computed by a scalar scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

section

abbrev Grove := (ℕ × ℕ) × Mem ℕ × Mem (Mem Bool) × Mem Bool

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}

abbrev count (w : Grove) := w.1.1
abbrev width (w : Grove) := w.1.2
abbrev pin (w : Grove) := w.2.1
abbrev mask (w : Grove) := w.2.2.1
abbrev chosen (w : Grove) := w.2.2.2

def live (w : Grove) := (range w.width).filter (fun i => w.chosen i)
def area (w : Grove) (t : ℕ) := (range w.width).filter (fun i => w.mask t i)
def level (w : Grove) (t : ℕ) := Nat.log 2 (w.area t).card
def levels (w : Grove) := tab 0 w.count w.level
def choice (w : Grove) (i k : ℕ) :=
  decide (w.levels i = w.levels k) && w.mask k (w.pin i)
def peak (w : Grove) (i : ℕ) := largest (w.choice i) (fun k => (k:ℤ)) w.count
def tops (w : Grove) := tab 0 w.count w.peak
def roots (w : Grove) := enumerate (fun i => decide (w.tops i = i)) w.count
def path (w : Grove) (k : ℕ) := enumerate (fun i => decide (w.tops i = k)) w.count
def chain (w : Grove) (k : ℕ) : Strip := ((w.width,w.path k),w.mask,w.chosen)

structure Sound (w : Grove) : Prop where
  has : ∀ i < w.count, w.pin i ∈ w.area i
  ordered : ∀ i j, i ≤ j → j < w.count → w.area i ⊆ w.area j ∨ Disjoint (w.area i) (w.area j)

namespace Sound
variable (g : w.Sound)
include g

theorem up (u : i ≤ j) (b : j < w.count) (m : k ∈ w.area i) (n : k ∈ w.area j) :
    w.area i ⊆ w.area j :=
  (g.ordered i j u b).resolve_right (fun d => disjoint_left.mp d m n)

theorem picked (b : i < w.count) :
    i ≤ w.tops i ∧ w.tops i < w.count ∧ w.level i = w.level (w.tops i) ∧
      w.area i ⊆ w.area (w.tops i) := by
  have h := (mem_filter.mp (g.has i b)).2
  have e : w.choice i i := by simp [choice,h]
  have m := largest_spec (w.choice i) (fun k => (k:ℤ)) w.count i b e
  have v : i ≤ w.peak i := by exact_mod_cast m.2
  have p : w.peak i < w.count := (largest_bound (w.choice i) (fun k => (k:ℤ)) w.count).elim
    id (fun h => by rw [peak,h];omega)
  have u : w.choice i (w.peak i) := m.1
  rw [choice,Bool.and_eq_true,decide_eq_true_eq,levels,tab_in _ _ b,tab_in _ _ p] at u
  rw [tops,tab_in _ _ b]
  exact ⟨v,p,u.1,g.up v p (g.has i b) (mem_filter.mpr ⟨(mem_filter.mp (g.has i b)).1,u.2⟩)⟩

theorem maximal (b : i < w.count) (d : j < w.count)
    (m : w.area i ⊆ w.area j) (e : w.level i = w.level j) :
    j ≤ w.tops i := by
  have u : w.choice i j := by
    rw [choice,Bool.and_eq_true,decide_eq_true_eq,levels,tab_in _ _ b,tab_in _ _ d]
    exact ⟨e,(mem_filter.mp (m (g.has i b))).2⟩
  rw [tops,tab_in _ _ b]
  exact_mod_cast (largest_spec (w.choice i) (fun k => (k:ℤ)) w.count j d u).2

theorem fixed (b : i < w.count) : w.tops (w.tops i) = w.tops i := by
  obtain ⟨_,d,e,m⟩ := g.picked b
  obtain ⟨l,u,v,k⟩ := g.picked d
  exact le_antisymm (g.maximal b u (m.trans k) (e.trans v)) l

theorem separated (b : i < w.count) (d : j < w.count) (h : w.tops i = i)
    (f : w.tops j = j) (e : w.level i = w.level j) (m : k ∈ w.area i)
    (n : k ∈ w.area j) : i = j := by
  rcases le_total i j with l|l
  · exact le_antisymm l ((g.maximal b d (g.up l d m n) e).trans_eq h)
  · exact le_antisymm ((g.maximal d b (g.up l b n m) e.symm).trans_eq f) l
end Sound

end Grove

end

/-! Slots with a shared maximal ancestor of comparable size lie on one chain. Equal masks may occur several times. -/
namespace Grove
variable {w : Grove} {r t i j k m : ℕ}

section

theorem area_le (w : Grove) (i : ℕ) : (w.area i).card ≤ w.width :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem is_slot (a : r < (w.chain k).len) :
    (w.chain k).slot r < w.count ∧ w.tops ((w.chain k).slot r) = k := by
  have u := (enumerate_spec (fun i => decide (w.tops i = k)) w.count).valid r a
  exact ⟨u.1,of_decide_eq_true u.2⟩

theorem along (a : r ≤ t) (b : t < (w.chain k).len) :
    (w.chain k).slot r ≤ (w.chain k).slot t := by
  rcases a.eq_or_lt with e|e
  · rw [e]
  exact (Contacts.Marked.sorted_enum _ _ _ _ e b).le

theorem is_root (a : t < w.roots.1) : w.roots.2 t < w.count ∧
    w.tops (w.roots.2 t) = w.roots.2 t := by
  have u := (enumerate_spec (fun i => decide (w.tops i = i)) w.count).valid t a
  exact ⟨u.1,of_decide_eq_true u.2⟩

theorem occurs (a : i < w.count) :
    ∃ r < (w.chain (w.tops i)).len, (w.chain (w.tops i)).slot r = i :=
  (enumerate_spec _ _).all _ a (decide_eq_true rfl)

theorem nonempty (a : t < w.roots.1) : 0 < (w.chain (w.roots.2 t)).len := by
  obtain ⟨u,e⟩ := is_root a
  have h := occurs u
  rw [e] at h
  obtain ⟨r,v,_⟩ := h
  exact Nat.zero_le _ |>.trans_lt v

namespace Sound
variable (g : w.Sound)
include g

theorem listed (a : i < w.count) : ∃ t < w.roots.1, w.roots.2 t = w.tops i :=
  (enumerate_spec _ _).all _ (g.picked a).2.1 (decide_eq_true (g.fixed a))

theorem similar (a : i < w.count) :
    (w.area (w.tops i)).card < 2*(w.area i).card := by
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w.area (w.tops i)).card
  have m := (g.picked a).2.2.1
  unfold level at m
  rw [← m,pow_succ] at b
  have e := Nat.pow_log_le_self 2 (card_pos.mpr ⟨_,g.has i a⟩).ne'
  omega

theorem inside (b : i < w.count) (d : j < w.count)
    (e : w.tops i = w.tops j) (t : i ≤ j) :
    w.area i ⊆ w.area j := by
  rcases g.ordered i j t d with f|f
  · exact f
  have y := (g.picked b).2.2.2
  have h := g.similar b
  rw [e] at y h
  have z := card_le_card (union_subset y (g.picked d).2.2.2)
  rw [card_union_of_disjoint f] at z
  have := g.similar d
  omega

theorem ascends (k : ℕ) : (w.chain k).Ascends := by
  intro i b r t h v m
  obtain ⟨u,e⟩ := is_slot (h.trans_lt v)
  obtain ⟨p,f⟩ := is_slot v
  have a := g.inside u p (e.trans f.symm) (along h v)
  obtain ⟨l,y⟩ := Bool.and_eq_true _ _ |>.mp m
  exact (Bool.and_eq_true _ _).mpr ⟨l,(mem_filter.mp (a (mem_filter.mpr ⟨mem_range.mpr b,y⟩))).2⟩
end Sound

end

/-! Each slot belongs to one chain. A real axis occurs in at most one chain of each binary size class. -/
abbrev piece (w : Grove) (t : ℕ) := w.chain (w.roots.2 t)
def shared (w : Grove) (t : ℕ) := w.live.filter (fun i => i ∈ w.area (w.roots.2 t))

theorem root_inj (u : i < w.roots.1) (v : j < w.roots.1) (e : w.roots.2 i = w.roots.2 j) :
    i = j :=
  (enumerate_spec (fun k => decide (w.tops k = k)) w.count).inject _ u _ v e

theorem roots_le (w : Grove) : w.roots.1 ≤ w.count := by
  rw [← card_range w.roots.1,← card_range w.count]
  apply card_le_card_of_injOn w.roots.2
  · exact fun _ a => mem_range.mpr (is_root (mem_range.mp a)).1
  · exact fun _ a _ b => root_inj (mem_range.mp a) (mem_range.mp b)

theorem length_le (w : Grove) (k : ℕ) :
    (w.chain k).len ≤ ((range w.count).filter fun i => w.tops i = k).card := by
  rw [← card_range (w.chain k).len]
  apply card_le_card_of_injOn (w.chain k).slot
  · intro i a
    obtain ⟨v,h⟩ := is_slot (mem_range.mp a)
    exact mem_filter.mpr ⟨mem_range.mpr v,h⟩
  · exact fun _ a _ b => (enumerate_spec (fun i => decide (w.tops i = k)) w.count).inject _
      (mem_range.mp a) _ (mem_range.mp b)

theorem length_small (w : Grove) (k : ℕ) : (w.chain k).len ≤ w.count :=
  (w.length_le k).trans ((card_filter_le _ _).trans_eq (card_range _))

theorem length_sum (w : Grove) : (∑ t ∈ range w.roots.1, (w.piece t).len) ≤ w.count := by
  refine le_trans (sum_le_sum (s:=range w.roots.1) (fun t _ => w.length_le (w.roots.2 t))) ?_
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)) (by simp)
  rw [← card_filter]
  apply card_le_one.mpr
  intro j a k b
  obtain ⟨u,v⟩ := mem_filter.mp a
  obtain ⟨p,q⟩ := mem_filter.mp b
  exact root_inj (mem_range.mp u) (mem_range.mp p) (v.symm.trans q)

theorem Sound.width_sum (g : w.Sound) :
    (∑ t ∈ range w.roots.1, (w.shared t).card) ≤
      w.live.card * (logFactor w.width+1) := by
  simp only [shared,card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => logFactor w.width+1) (fun i _ => ?_)) (by simp)
  rw [← card_filter,← card_range (logFactor _ + 1)]
  apply card_le_card_of_injOn (fun t => w.level (w.roots.2 t))
  · intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((area_le _ _).trans (Nat.le_add_right _ 2))))
  · intro t ht v hv e
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨c,d⟩ := mem_filter.mp hv
    obtain ⟨u,f⟩ := is_root (mem_range.mp a)
    obtain ⟨l,z⟩ := is_root (mem_range.mp c)
    exact root_inj (mem_range.mp a) (mem_range.mp c) (g.separated u l f z e b d)

end Grove

end NR53.Nested
