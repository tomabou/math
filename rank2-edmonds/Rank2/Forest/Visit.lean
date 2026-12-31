import Rank2.Forest.Ballot

/-!
# What is learned in a complete pass
An ordered scan may stop early only if some positive request will
be processed. In a batched pass a shortage of requests gives the
gap certificate.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Charge
open scoped Classical

structure Visit {m p : ℕ} (Y : Memory m p) where
  first : Ballot Y
  reply : Screening.Reply Y.nodes

namespace Visit

variable {m p k : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {single : Bool} {o : Visit Y}

structure Valid (o : Visit Y) (single : Bool) (k : ℕ)
    (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) : Prop where
  tables : o.first.Valid k C R v u
  poll : Screening.Correct single (Inner.size Y.forest) (Inner.label Y.forest C (R*v))
    (o.first.pending single k) o.reply

def jobs (o : Visit Y) := o.first.outside ∪ o.reply.chosen

def demand (o : Visit Y) := o.first.starts.card + o.jobs.card

def volume (o : Visit Y) := ∑ i ∈ o.reply.chosen, Inner.size Y.forest i

def scale (o : Visit Y) := 24236*(o.demand + o.volume)

def Advance (o : Visit Y) (single : Bool) (d : ℕ) :=
  if single then 0 < o.demand else d ≤ 8*o.demand

def full (o : Visit Y) (single : Bool) :=
  single = false ∨ o.demand = 0

def Good (o : Visit Y) (k : ℕ) (i : Y.forest.Chosen) :=
  Inner.size Y.forest i ≤ k ∧ i.val ∉ o.jobs

theorem empty (ho : o.demand = 0) :
    o.first.starts = ∅ ∧ o.first.outside = ∅ ∧ o.reply.chosen = ∅ := by
  simpa [demand,jobs] using ho

theorem positive (o : Visit Y) {d : ℕ} (hd : 0 < d) (ha : o.Advance single d) :
    0 < o.demand := by unfold Advance at ha; split at ha <;> omega

theorem finished {d : ℕ} (ha : ¬o.Advance single d) (hd : 0 < d) :
    o.full single ∧ 8*o.demand < d := by
  unfold Advance at ha
  unfold full
  cases single <;> simp_all <;> omega

theorem jobs_touched (o : Visit Y) :
    o.first.outside ⊆ o.jobs ∧ o.reply.chosen ⊆ o.jobs :=
  ⟨Finset.subset_union_left,Finset.subset_union_right⟩

theorem valid_volume (o : Visit Y) : o.volume ≤ m :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (by intros; exact Nat.zero_le _)).trans (total_count_le _ Y.cover.apart)

theorem demand_le (o : Visit Y) : o.demand ≤ 2*m := by
  have h : o.first.starts.card ≤ m := by simpa using Finset.card_le_univ o.first.starts
  have ht := (Finset.card_le_univ o.jobs).trans (Y.cover.bound.trans (count_le _))
  unfold demand
  omega

theorem scale_le (o : Visit Y) : o.scale ≤ 72708*m := by
  have := o.valid_volume
  have := o.demand_le
  unfold scale
  omega

theorem Valid.inside (ho : o.Valid single k C R v u) :
    o.reply.seen ⊆ o.first.eligible k :=
  ho.poll.tested.trans (o.first.pending_sub single k)

theorem Valid.target (ho : o.Valid single k C R v u) :
    o.jobs ⊆ Ballot.targets Y k :=
  Finset.union_subset ho.tables.tested
    (ho.poll.found.trans (ho.poll.tested.trans (o.first.pending_target single k)))

theorem Valid.assigned (ho : o.Valid single k C R v u) :
    ∀ i ∈ o.jobs, Y.forest.selected i = true :=
  fun _ hi => (Ballot.target.mp (ho.target hi)).1

theorem Valid.separate (ho : o.Valid single k C R v u) :
    Disjoint o.first.outside o.reply.chosen := by
  refine Finset.disjoint_left.mpr fun i hi he => ?_
  exact (Finset.mem_sdiff.mp (ho.inside (ho.poll.found he))).2 hi

theorem Valid.total (ho : o.Valid single k C R v u) :
    o.demand = o.first.starts.card + (o.first.outside.card+o.reply.chosen.card) := by
  rw [demand,jobs,Finset.card_union_of_disjoint ho.separate]

theorem Valid.passed (ho : o.Valid single k C R v u) (hf : o.full single)
    (i : Y.forest.Chosen) (hi : o.Good k i) (t : Fin m → K) :
    Y.forest.exteriorTable C (R*v) i = 0 ∧
    Vanishes ((Y.forest.tree i).predicted C (R*v)) C (R*v) (Y.forest.set i) t := by
  have h₁ : i.val ∉ o.first.outside := fun h => hi.2 (o.jobs_touched.1 h)
  have h₂ : i.val ∉ o.reply.chosen := fun h => hi.2 (o.jobs_touched.2 h)
  have hs : single = false ∨ o.reply.chosen = ∅ :=
    hf.imp_right fun h => (empty h).2.2
  have he : o.first.pending single k = o.first.eligible k := by
    rcases hf with hf|hf
    · simp [Ballot.pending,hf]
    · simp [Ballot.pending,(empty hf).1,(empty hf).2.1]
  refine ⟨ho.tables.closed _ hi.1 h₁,Inner.absent ho.poll hs _ ?_ h₂ _⟩
  rw [he]
  exact Finset.mem_sdiff.mpr ⟨Ballot.target.mpr ⟨i.property,hi.1⟩,h₁⟩

theorem Valid.fixed (ho : o.Valid single k C R v u) (hp : Y.Prepared C R v)
    (hk : m ≤ k) (he : o.demand = 0) : Station.Fixed Y C R v := by
  have ht (i : Y.forest.Chosen) := ho.passed (.inr he) i
    ⟨(count_le _).trans hk,fun h => by
      have hc := Finset.card_pos.mpr (show o.jobs.Nonempty from ⟨_,h⟩)
      unfold demand at he
      omega⟩ 0
  exact ⟨hp.kept,hp.valid,hp.blocked,ho.tables.second_clear hp (empty he).1,
    fun i => (ht i).1,fun i => (ht i).2⟩

end Visit
end Rank2.Forest
