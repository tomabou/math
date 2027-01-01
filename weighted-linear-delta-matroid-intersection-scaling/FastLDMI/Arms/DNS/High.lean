import FastLDMI.Arms.DNS.Forced
import FastLDMI.Arms.DNS.Majority
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Test sides with a high-degree axis

In a candidate of size at most `a`, one degree greater than `3a`
forces every exposed row to have degree greater than `2a`. Conversely
any such row is exposed. The ratio on two exposed rows is identified
by majority, even if all the internal columns have arbitrary entries.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable [DecidableEq K]
variable {c : K}


def high (h : V → V) (B : Matrix V V K) (s : Finset V) (k a : ℕ) : Gauge V where
  space := s
  accept u := Side h B s u ∧ u.card ≤ a ∧ ∃ i ∈ u, 3*a < degree B s i
  eligible i := 2*a < degree B s i
  cap := ceiling a
  cost := tariff k a

def voteRatio (B : Matrix V V K) (adj : V → List V) (i j : V) :=
  (vote B i j (adj j)).result.1

theorem vote_agrees (g : Cached B s a adj) (p : j ∈ s) (q : 2*a < degree B s j)
    (f : (high h B s k a).forces i j) :
    Agrees B (high h B s k a) i j (voteRatio B adj i j) := by
  intro u z m
  have y := f u z m
  obtain ⟨d,e,_⟩ := z
  obtain ⟨r,t,w⟩ := d.split
  obtain ⟨c,v⟩ := sameOutside w m y (outside_of_degree (by omega : a < degree B s j) e)
  have eq : voteRatio B adj i j = c := by
    refine majority B i j u (g j p).nodup ?_ ?_
    · intro x a b
      obtain ⟨u',n⟩ := g.mem p a
      rw [v _ (mem_sdiff.mpr ⟨u',b⟩),mul_div_cancel_right₀ _ n]
    have u := (g.pivot p).mpr q
    omega
  rw [eq]
  exact v

theorem high_decide (g : Agrees B (high h B s k a) i j c)
    (p : 2*a < degree B s j) (q : (high h B s k a).forces j i)
    (m : Sample (diff B s i j c) (a+1) l) :
    Matched B (high h B s k a) [i,j] (some i) (some j)
      (if a < l.length then none else some ⟨some j,l⟩) := by
  split
  next w =>
    have z : (high h B s k a).excluded i := by
      intro u y e
      have b := (card_le_card (m.subset.trans (g.subset y e))).trans y.2.1
      rw [List.toFinset_card_of_nodup m.nodup] at b
      exact (not_lt.mpr b) w
    intro x b
    rcases List.mem_cons.mp b with rfl|e
    · exact z
    rw [List.mem_singleton.mp e]
    exact q.excluded z
  next w =>
    exact g.bridge p q (m.exact_of_lt (by omega))
      (show l.length ≤ 6*a+2 by omega)

def highSeed (a : ℕ) (mate : V → V) (adj : V → List V) (i : V) (T : Seg V) : Pulse V :=
  ⟨(T,some (opening mate adj i (decide (2*a < (adj i).length)))),
    steps [.read,.read,.mul,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,
      .write,.write,.write,.write,.write,.write,.write,.write]⟩

def highCompare (B : Matrix V V K) (adj : V → List V) (a : ℕ) (i j : V) (T : Seg V) :
    Pulse V :=
  let v := vote B i j (adj j)
  let r := T.collect B i j v.result.1 (a+1)
  ⟨(r.result.1,if a < r.result.2.length then none else some ⟨some j,r.result.2⟩),
    v.time+r.time+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.add,.read,
      .jump,.read,.read,.read,.jump,.read,.read,.read,.write,.write,.write,.write,.write]⟩

def highOps (B : Matrix V V K) (mate : V → V) (adj : V → List V) (a : ℕ) : Operations V :=
  ⟨highSeed a mate adj,highCompare B adj a⟩

theorem high_seed (u : Partners h s mate) (w : Whole h s)
    (g : Cached B s a adj) (p : i ∈ s) (k : ℕ) :
    Attached h B (high h B s k a) [i] (highSeed a mate adj i T).result.2 := by
  apply open_block (G := high h B s k a) (a := a) u w g p _ rfl (fun _ v => v.1.whole)
  · intro v;exact (g.pivot p).mp (of_decide_eq_true v)
  · intro v
    have z := mt (g.pivot p).mpr (of_decide_eq_false v)
    change degree B s i ≤ 3*a
    omega
  intro v t q y
  obtain ⟨b,d,j,m,e⟩ := q
  exact mt (high_iff b d y m e).mp (mt (g.pivot p).mpr (of_decide_eq_false v))

theorem high_paid (u : Index B xs k s T) (g : Cached B s a adj) (p : i ∈ s) (q : j ∈ s) :
    Paid B (high h B s k a) xs k T (tariff k a) (highCompare B adj a i j T) := by
  have m := u.collect p q (vote B i j (adj j)).result.1 (a+1)
  refine ⟨m.index,?_⟩
  have y := m.cost
  have r := (g j q).short
  simp only [highCompare,steps,List.length_cons,List.length_nil,vote_time]
  have e : expense k (a+1) + 4 + 25*(3*a+1) + 24 ≤ tariff k a := by
    unfold expense tariff; ring_nf;omega
  omega

theorem high_supplies (xs : List V) (k : ℕ) (u : Partners h s mate) (w : Whole h s)
    (g : Cached B s a adj) : Supplies h B (high h B s k a) xs k (highOps B mate adj a) := by
  refine ⟨fun _ v => v.1.proper,?_,?_⟩
  · intro T t i p
    refine ⟨⟨t,?_⟩,high_seed u w g p k⟩
    simp only [highOps,highSeed,steps,List.length_cons,List.length_nil,high,tariff]
    ring_nf;omega
  intro T t i p j q _ e f r
  have t : Index B xs k s T := t
  have v := t.collect p q (voteRatio B adj i j) (a+1)
  exact ⟨high_paid t g p q,high_decide (vote_agrees g q e f) e r v.sample⟩

end FastLDMI.Arms.DNS
