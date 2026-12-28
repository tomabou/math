import GMP.Near.Bins.Spill

/-!
# Laying out the candidate references of one state

Every owner first has its direct bins in order, then a block
of equal length for each cut. A marked occurrence is guaranteed
to appear. Multiple occurrences of a singleton reference do not
affect membership in the union.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Guides := Array ℕ × Array ℕ
abbrev Queue := Array Ref

def slot (x : Epoch) (a : Guides) (t : ℕ) : Ref :=
  let u := load a.2 t
  let j := t-base x u
  if j < direct x then block x.1 (join (direct x) u j)
  else
    let w := gap x u
    let b := j-direct x
    spill x a.1 u (b/w) (b%w)

def locate (q : Queue) (t : ℕ) : Ref := q[t]?.getD (0,0)
def Within (x : Epoch) (u t : ℕ) := base x u ≤ t ∧ t < base x (u+1)

def Sends (x : Epoch) (u : ℕ) (v : Ref) :=
  (∃ k < direct x, v = block x.1 (join (direct x) u k)) ∨ Spilled x u v

structure Queued (x : Epoch) (q : Queue) : Prop where
  size : q.size = slots x
  sound : ∀ u < heads x, ∀ t, Within x u t → Sends x u (locate q t)
  block : ∀ u < heads x, ∀ k < direct x,
    ∃ t, Within x u t ∧ locate q t = block x.1 (join (direct x) u k)
  solo : ∀ i, Marked x i →
    ∃ t, Within x (owner (file x.1) i) t ∧ locate q t = solo x.1 i

structure Guided (x : Epoch) (a : Guides) : Prop where
  ok : Correct x
  plans : Planned x a.1
  runs : Repeated (heads x) (base x) a.2

variable {x : Epoch} {a : Guides} {q : Queue} {u t k j b i : ℕ}

theorem Within.lt (m : Within x u t) (h : Correct x) (hu : u < heads x) :
    t < slots x := m.2.trans_le (h.base_mono _ _ hu le_rfl)

theorem Guided.owner (h : Guided x a) (hu : u < heads x) (m : Within x u t) :
    load a.2 t = u :=
  h.runs.in_run h.ok.base_mono hu m.1 m.2

theorem Guided.slot (h : Guided x a) (hu : u < heads x) (m : Within x u t) :
    Sends x u (Bins.slot x a t) := by
  have hi := m.2
  have lo := m.1
  rw [h.ok.base_succ hu] at hi
  simp only [Bins.slot,h.owner hu m]
  split
  next small => exact .inl ⟨_,small,rfl⟩
  next rest =>
    apply Or.inr
    apply h.plans.spill h.ok hu
    exact (Nat.div_lt_iff_lt_mul (h.ok.gap_pos hu)).mpr (by omega)

theorem Guided.direct_at (h : Guided x a) (hu : u < heads x) (hk : k < direct x) :
    Within x u (base x u + k) ∧
    Bins.slot x a (base x u + k) = block x.1 (join (direct x) u k) := by
  have m : Within x u (base x u + k) := by
    rw [Within,h.ok.base_succ hu]
    omega
  exact ⟨m,by simp only [Bins.slot,h.owner hu m,Nat.add_sub_cancel_left,ite_eq_left hk]⟩

def spillAt (x : Epoch) (u j b : ℕ) := base x u+(direct x+join (gap x u) j b)

theorem Guided.spill_at (h : Guided x a) (hu : u < heads x) (hj : j < x.2.size)
    (hb : b < gap x u) :
    Within x u (spillAt x u j b) ∧ Bins.slot x a (spillAt x u j b) = spill x a.1 u j b := by
  have m : Within x u (spillAt x u j b) := by
    have := join_lt hj hb
    rw [Within,spillAt,h.ok.base_succ hu]
    omega
  refine ⟨m,?_⟩
  rw [Bins.slot,h.owner hu m]
  have big : ¬ direct x+join (gap x u) j b < direct x := by omega
  simp only [spillAt,Nat.add_sub_cancel_left,ite_eq_right big]
  simp only [join,Nat.mul_comm j,
    Nat.mul_add_div (h.ok.gap_pos hu),Nat.mul_add_mod,Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb,Nat.add_zero]

theorem Guided.queued (h : Guided x a) (table : Exact (slots x) (Bins.slot x a) q) :
    Queued x q := by
  have eq (u t) (hu : u < heads x) (m : Within x u t) : locate q t = Bins.slot x a t := by
    rw [locate,table.cell t (m.lt h.ok hu)]
    rfl
  refine ⟨table.size,?_,?_,?_⟩
  · intro u hu t m
    rw [eq u t hu m]
    exact h.slot hu m
  · intro u hu k hk
    obtain ⟨m,same⟩ := h.direct_at hu hk
    exact ⟨_,m,(eq _ _ hu m).trans same⟩
  intro i marked
  have hu := h.ok.1.good.fit i marked.1
  obtain ⟨j,hj,b,hb,out⟩ := h.plans.issued h.ok marked
  obtain ⟨m,same⟩ := h.spill_at hu hj hb
  exact ⟨_,m,(eq _ _ hu m).trans (same.trans out)⟩

end GMP.Near.Bins
