import FastLDMI.HI.Reprice

/-!
# Closing a round

At completion the only facts about the scan needed by the clock are
the two lower bounds below. All contacts between distinct labelled
blocks have sum strictly greater than d. Every labelled neighbor of
an unseen axis has doubled level at least d.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ} {e a i j x y : V T I R}
    {H : Finset (V T I R)} {L : Ledger (V T I R)} {k : I}

structure Finished (B : Board T I R K) (d : ℕ) : Prop where
  cross : ∀ i ∈ B.assigned, ∀ j ∈ B.assigned, B.owner i ≠ B.owner j →
    Edge B.matrix i j → d < B.level i + B.level j
  unseen : ∀ i ∈ B.assigned, ∀ j ∉ B.known, Edge B.matrix i j → d ≤ 2 * B.level i

omit [Fintype T] in
theorem Road.next (s : Road B.matrix B.rank (B.early d) a e i H) :
    Road B.matrix B.rank (B.early (d+1)) a e i H := by
  induction s with
  | last w => exact .last ⟨w.gate,w.step,w.body,Nat.lt_succ_of_lt w.parent⟩
  | more w _ dis ih => exact .more ⟨w.gate,w.step,w.body,Nat.lt_succ_of_lt w.parent⟩ ih dis

namespace Canopy
variable (h : Canopy B d)
include h

theorem next : Canopy B (d+1) := by
  refine ⟨⟨h.alt,h.ranks,h.order,h.later,h.live,h.marked,h.single,h.roots,h.named,
    ?_,h.quiet,h.tips,?_⟩,h.grown,h.inhabited,h.tips_equal⟩
  · intro e he
    have o := h.outer _ he
    refine ⟨o.shape,o.contents,o.above,o.link,o.parent,Nat.lt_succ_of_lt o.early,?_⟩
    intro u hi act
    obtain ⟨P,s,r⟩ := o.routes _ hi act
    exact ⟨P,s,Road.next (B := B) r.road,r.closed,r.data⟩
  intro i hi lt
  obtain ⟨j,k,m,e,sum⟩ := h.high i hi (by omega)
  exact ⟨j,k,m,e,Nat.le_succ_of_le sum⟩

theorem old_zone (lab : i ∈ B.assigned) (m : B.owner i ∈ B.heads) :
    i ∈ B.zone (B.owner i) :=
  mem_erase.mpr ⟨B.label_ne lab m,B.mem_block.mpr ⟨h.marked lab,rfl⟩⟩

theorem shared (lab : i ∈ B.assigned) (act : j ∈ B.assigned)
    (same : B.owner i = B.owner j) (hit : Edge B.matrix i j) :
    ∃ e ∈ B.heads, i ∈ B.zone e ∧ j ∈ B.zone e := by
  have m : B.owner i ∈ B.heads := by
    apply h.member lab
    rintro ⟨t,rfl⟩
    have l : j ∈ B.block (root t) :=
      B.mem_block.mpr ⟨h.marked act,same.symm.trans (h.terminal t)⟩
    rw [h.single] at l
    exact h.alt.ne hit (mem_singleton.mp l).symm
  exact ⟨_,m,h.old_zone lab m,by rw [same]; exact h.old_zone act (same ▸ m)⟩

theorem dormant (n : i ∉ B.known) : B.delta i = 0 := by
  have no : i ∉ B.assigned := fun m => n (h.marked m)
  simp [Board.delta,no,n]

variable (z : Atlas B L)
include z

theorem real (i : I) :
    B.delta (fst i) + B.delta (snd i) + 2 * together (pulse L) (fst i) (snd i) = 0 := by
  by_cases seen : i ∈ B.seen
  · obtain ⟨l,r⟩ := h.real_live seen
    have m := h.member l (by rintro ⟨t,e⟩; simp [fst,root] at e)
    have a := h.old_zone l m
    have b : snd i ∈ B.zone (B.owner (fst i)) :=
      mem_erase.mpr ⟨B.label_ne r m,(h.pair m).mp (mem_of_mem_erase a)⟩
    rw [Board.delta_label l,Board.delta_label r,z.together_eq m a b]
    norm_num
  have l : fst i ∉ B.known := fun m => seen (mem_fst.mp m)
  have r : snd i ∉ B.known := fun m => seen (mem_snd.mp m)
  rw [h.dormant l,h.dormant r,z.together_zero h.toForest (fun m => l (h.marked m))]
  norm_num

theorem aux_balance (j : R) (used : j ∈ B.used) :
    B.delta (bud j) + B.delta (tip j) + 2 * together (pulse L) (bud j) (tip j) = 0 := by
  have t := (h.tips _ used).1
  by_cases b : bud j ∈ B.assigned
  · have m := h.member b (by rintro ⟨r,e⟩; simp [bud,root] at e)
    have a := h.old_zone b m
    have c : tip j ∈ B.zone (B.owner (bud j)) :=
      mem_erase.mpr ⟨B.label_ne t m,(h.auxiliary m).mp (mem_of_mem_erase a)⟩
    rw [Board.delta_label b,Board.delta_label t,z.together_eq m a c]
    norm_num
  rw [Board.delta_head (B.mem_head.mpr ⟨mem_bud.mpr used,b⟩),Board.delta_label t,
    z.together_zero h.toForest b]
  norm_num

variable (done : Finished B d)
include done

theorem slack (hit : Edge B.matrix i j)
    (bad : B.delta i + B.delta j + 2 * together (pulse L) i j < 0) :
    CutList.dist (cuts L) i j ≤ B.price L d i + B.price L d j + B.delta i + B.delta j := by
  have nn := together_nn (pulse L) i j
  have prev := together_nn (cuts L) i j
  have sum := charge_eq (cuts L) i j
  rw [Board.price,Board.price]
  by_cases hi : i ∈ B.assigned <;> by_cases hj : j ∈ B.assigned
  · rw [Board.delta_label hi,Board.delta_label hj] at bad ⊢
    rw [Board.base_label hi,Board.base_label hj]
    by_cases same : B.owner i = B.owner j
    · obtain ⟨e,m,a,b⟩ := h.shared hi hj same hit
      rw [z.together_eq m a b] at bad
      omega
    have := done.cross i hi j hj same hit
    omega
  · rw [Board.delta_label hi] at bad ⊢
    by_cases k : j ∈ B.known
    · rw [Board.delta_head (B.mem_head.mpr ⟨k,hj⟩)] at bad
      omega
    rw [h.dormant k,Board.base_label hi,h.unknown k]
    have := done.unseen i hi j k hit
    omega
  · rw [Board.delta_label hj] at bad ⊢
    by_cases k : i ∈ B.known
    · rw [Board.delta_head (B.mem_head.mpr ⟨k,hi⟩)] at bad
      omega
    rw [h.dormant k,Board.base_label hj,h.unknown k]
    have := done.unseen j hj i k (h.alt.flip hit)
    omega
  unfold Board.delta at bad
  rw [if_neg hi,if_neg hj] at bad
  split_ifs at bad <;> omega

theorem tick : Tick B.matrix B.used (cuts L) (B.price L d) B.delta (pulse L) :=
  ⟨z.pulse_proper,fun t => Board.delta_label (h.live (h.roots t).1),h.real z,h.aux_balance z,
    fun _ _ => h.slack z done⟩

theorem finish (safe : Safe B.matrix B.used (cuts L) (B.price L d) d) :
    Safe B.matrix B.used (cuts (Ledger.tick L)) (B.price (Ledger.tick L) (d+1)) (d+1) := by
  apply (safe.tick (h.tick z done)).congr z.tick.cuts_proper _ (Board.updated ..)
  intro i j
  rw [dist_tick,dist_append]

end Canopy
end FastLDMI.HI
