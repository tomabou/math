import GMP.Time.Search.Mutual

/-!
# Charging reservations by suffix sizes

The first two types of charge use a high vertex and a dyadic rank of
a subtree size or suffix size. When neither has doubled, the suffix
rank can instead be charged injectively to the low vertex. This proof
does not sum logarithms over heavy paths.
-/

namespace GMP.Search

namespace Reservation

def suffix (e : Reservation) : ℕ := e.release.tailSize e.x

def Previous (S : Finset Reservation) (e f : Reservation) : Prop :=
  f ∈ S ∧ f.x = e.x ∧ f.issued < e.issued

def Grows (S : Finset Reservation) (e : Reservation) : Prop :=
  ∀ f, Previous S e f → 2 * f.release.width ≤ e.release.width

def Extends (S : Finset Reservation) (e : Reservation) : Prop :=
  ∀ f, Previous S e f → 2 * f.suffix ≤ e.suffix

/-- A previous release whose width and suffix are both large. -/
structure Large (S : Finset Reservation) (e f : Reservation) : Prop where
  prev : Previous S e f
  width : e.release.width < 2 * f.release.width
  suffix : e.suffix < 2 * f.suffix

def Remaining (S : Finset Reservation) (e : Reservation) : Prop :=
  ∃ f, Large S e f

end Reservation

theorem rank_lt {a b : ℕ} (ha : 0 < a) (h : 2*a ≤ b) :
    Nat.log 2 a < Nat.log 2 b := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_succ', Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ ha.ne')).trans (by rwa [Nat.mul_comm])

namespace LocalGraph

open Reservation

variable {T : MergeTree} {G : LocalGraph T} {S : Finset Reservation}
variable {e f u : Reservation}

theorem Issued.suffix_pos (h : G.Issued e) : 0 < e.suffix := h.cross.1.tail_pos

/-- If the two failed tests have different witnesses, use the later one. -/
theorem Ledger.remaining (h : G.Ledger S)
    (hw : ¬Grows S e) (hs : ¬Extends S e) : Remaining S e := by
  obtain ⟨u,hu⟩ := not_forall.mp hw
  obtain ⟨v,hv⟩ := not_forall.mp hs
  obtain ⟨hu,hu'⟩ := not_imp.mp hu
  obtain ⟨hv,hv'⟩ := not_imp.mp hv
  rcases le_total u.issued v.issued with ht | ht
  · have hm := (h.high_mono hu.1 hv.1 (hu.2.1.trans hv.2.1.symm) ht).1
    exact ⟨v,hv,(lt_of_not_ge hu').trans_le (Nat.mul_le_mul_left _ hm),lt_of_not_ge hv'⟩
  · have hm := (h.high_mono hv.1 hu.1 (hv.2.1.trans hu.2.1.symm) ht).2
    exact ⟨u,hu,lt_of_not_ge hu',(lt_of_not_ge hv').trans_le (Nat.mul_le_mul_left _ hm)⟩

/-- The large previous join is a left-aligned prefix of the present
join. Its right end lies no farther than the split. -/
theorem Ledger.prefix (h : G.Ledger S) (he : e ∈ S) (hu : Large S e u) :
    u.release.date ≤ e.issued ∧ u.release.lo = e.release.lo ∧
    u.release.hi ≤ e.release.mid := by
  obtain ⟨hu',hx,ht⟩ := hu.prev
  have he' := h.issued _ he
  have ha := h.issued _ hu'
  have hd := h.high_wait hu' he hx (by rintro rfl; omega) ht.le
  have hb := MergeTree.nested_lt G.valid ha.cell he'.cell ha.cross.1
    (by rw [hx]; exact he'.cross.1) (hd.trans_lt he'.before)
  exact ⟨hd,hb.large hu.width⟩

/-- A remaining charge lies on the low side of the split, whose size
is strictly less than half the high vertex's suffix. -/
theorem Ledger.short_right (h : G.Ledger S) (he : e ∈ S) (hr : Remaining S e) :
    e.release.mid ≤ e.y ∧ 2 * (e.release.hi - e.release.mid) < e.suffix := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨_,_,hhi⟩ := h.prefix he hu
  have hc := (h.issued _ he).cross
  have hx := (h.issued _ hu.prev.1).cross.1
  have heq := hu.prev.2.1
  have hs := hu.suffix
  simp only [Cell.Cross, Cell.Contains, suffix, Cell.tailSize] at hc hx hs ⊢
  omega

/-- At different joins charged to y, the earlier join lies inside
the right child of the later join. The suffix rank increases. -/
theorem Ledger.nested_rank (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hy : e.y = f.y) (hd : e.release.date < f.release.date) (hr : Remaining S f) :
    Nat.log 2 e.suffix < Nat.log 2 f.suffix := by
  have a := h.issued _ he
  have b := h.issued _ hf
  have hb := MergeTree.nested_lt G.valid a.cell b.cell a.cross.2.1
    (by rw [hy]; exact b.cross.2.1) hd
  obtain ⟨hmid,ht⟩ := h.short_right hf hr
  have hx := a.cross.1
  have hy' := a.cross.2.1
  apply rank_lt a.suffix_pos
  rcases hb.side with hl | hr <;>
    simp only [Cell.Left,Cell.Right,Cell.Contains,suffix,Cell.tailSize] at * <;> omega

/-- At the same join, the later high vertex must be past the end of
the earlier witness. The suffix rank decreases. -/
theorem Ledger.shared_rank (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hy : e.y = f.y) (hne : e ≠ f) (ht : e.issued ≤ f.issued)
    (hd : e.release.date = f.release.date) (hr : Remaining S e) :
    Nat.log 2 f.suffix < Nat.log 2 e.suffix := by
  have a := h.issued _ he
  have b := h.issued _ hf
  have hv := MergeTree.same_date G.valid a.cell b.cell a.cross.2.1
    (by rw [hy]; exact b.cross.2.1) hd
  obtain ⟨u,hu⟩ := hr
  obtain ⟨hw,hl,_⟩ := h.prefix he hu
  have hn := h.overtake he hf hy hne ht (by rw [hd]; exact b.before)
  have hnot : ¬u.release.Contains f.x := fun hc =>
    hn.not_ge ((G.live (h.issued _ hu.prev.1).cell hc).trans hw)
  have hx := b.cross.1
  have hx' := a.cross.1
  have heq := hu.prev.2.1
  have hs := hu.suffix
  apply rank_lt b.suffix_pos
  simp only [Cell.Contains, suffix, Cell.tailSize, hv] at hnot hx hx' hs hl ⊢
  omega

theorem Ledger.low_unique (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hy : e.y = f.y) (hr : Remaining S e) (hr' : Remaining S f)
    (hs : Nat.log 2 e.suffix = Nat.log 2 f.suffix) : e = f := by
  by_contra hn
  rcases lt_trichotomy e.release.date f.release.date with hlt | heq | hgt
  · exact hs.not_lt (h.nested_rank he hf hy hlt hr')
  · rcases le_total e.issued f.issued with ht | ht
    · exact hs.symm.not_lt (h.shared_rank he hf hy hn ht heq hr)
    · exact hs.not_lt (h.shared_rank hf he hy.symm (Ne.symm hn) ht heq.symm hr')
  · exact hs.symm.not_lt (h.nested_rank hf he hy.symm hgt hr)

end LocalGraph

end GMP.Search
