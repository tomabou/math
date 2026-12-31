import NR53.BundleRenewOutput
import NR53.StableRankDebit
import NR53.SealMark
import NR53.SealFill
import NR53.SealKeys
import NR53.SealRefresh

/-! The paid scan already leaves the entire chronological file, with no residual old suffix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}

def fileOf (s : Pause F) : Log.Book := s.1.1.1.1.2
def depthOf (s : Pause F) := s.1.1.1.1.1

theorem Scanned.settledFile (p : Scanned u s d₀ T t e j m l) :
    Log.Shows (depthOf s) T (fileOf s) w.dye (writtenSet d₀.L) d₀.order := by
  obtain ⟨_,f⟩ := p.complete.2.1
  exact w.splice_finish f.mixed c.cutoff

theorem Scanned.priors (p : Scanned u s d₀ T t e j m l) :
    Log.Shows (depthOf s) T (fileOf s) y.dye (writtenSet d₀.L) (Guide.prior d₀.order n) :=
  p.settledFile.restrict_order (fun _ _ _ _ => Guide.prior_lt.symm)

def extrasOf (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) := w.insertions y v.L

def stay (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  y.ranksIn \ extrasOf y v

def dropList (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  writtenSet v.L \ stay y v

/-! Retain every live unmodified primary, including those which did not have an old rank before this scan. -/
theorem extra_iff : i ∈ extrasOf y d₀ ↔ i ∈ y.guide.needed d₀.L := by
  simp only [extrasOf,insertions,mem_filter,mem_univ,true_and]

theorem stay_iff : i ∈ stay y d₀ ↔ y.guide.active i ∧ i ∉ y.guide.needed d₀.L := by
  rw [stay,mem_sdiff,extra_iff]
  simp [ranksIn]

theorem extra_sub : extrasOf y d₀ ⊆ y.ranksIn :=
  fun _ a => mem_filter.mpr ⟨mem_univ _,((extra_iff y).mp a).1⟩

theorem unite : stay y d₀ ∪ extrasOf y d₀ = y.ranksIn :=
  sdiff_union_of_subset (extra_sub y)

theorem Scanned.stays (p : Scanned u s d₀ T t e j m l) : stay y d₀ ⊆ writtenSet d₀.L := by
  intro i a
  obtain ⟨h,b⟩ := (stay_iff y).mp a
  obtain ⟨_,_,_,q⟩ := p.complete.1
  exact mem_filter.mpr ⟨mem_univ _,(y.guide.normalized_all
    (w.scan_sealed c.ranked c.schedule y q) h).resolve_right b⟩

theorem Scanned.stable (p : Scanned u s d₀ T t e j m l) (a : i ∈ stay y d₀) :
    Guide.prior d₀.order n i = y.guide.layout d₀.L d₀.order n Fin.val i := by
  have h : i ∈ primary d₀.L := (mem_filter.mp (p.stays y a)).2
  rw [Guide.layout,revised,ite_eq_right ((stay_iff y).mp a).2,ite_eq_left h]

/-! Prior and inserted positions use a pair of ordinary indices. Sorting insertions by their physical axis suffices even for shared group starts. -/
section
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}

theorem left_of_end (x : Fin n) :
    (n+1)*b₁+x.val < (n+1)*b₂+n ↔ b₁ ≤ b₂ := by
  constructor
  · intro r
    by_contra! h
    have p := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at p
    omega
  exact fun h => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h) x.isLt

theorem end_of_left (x : Fin n) :
    (n+1)*b₁+n < (n+1)*b₂+x.val ↔ b₁ < b₂ := by
  constructor
  · intro r
    exact lt_of_not_ge fun h => ((left_of_end x).mpr h).not_ge r.le
  intro h
  have p := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at p
  omega

theorem ordered_tie (h : i < i') :
    (n+1)*b₁+i.val < (n+1)*b₂+i'.val ↔ b₁ ≤ b₂ := by
  refine ⟨fun a => (left_of_end i).mp (a.trans (Nat.add_lt_add_left i'.isLt _)),?_⟩
  exact fun a => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ a) h

def BoundaryMap (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (s : Pause F) (p : Mem ℕ) :=
  ∀ i ∈ extrasOf y v, ∃ q ∈ writtenSet v.L, p i.val = Log.handle (fileOf s) q ∧
    v.order q = y.guide.startRank v.L v.order i

theorem layout_added (a : i ∈ extrasOf y d₀) :
    y.guide.layout d₀.L d₀.order n Fin.val i =
      (n+1)*y.guide.startRank d₀.L d₀.order i+i.val := by
  rw [Guide.layout,revised,ite_eq_left ((extra_iff y).mp a)]
  rfl

/-! Classify every live entry against every retired cut. The sorted queue fixes all tie-breaking decisions. -/
theorem Scanned.distinct (p : Scanned u s d₀ T t e j m l) :
    Set.InjOn (y.guide.layout d₀.L d₀.order n Fin.val) y.ranksIn := by
  obtain ⟨_,_,_,q⟩ := p.complete.1
  exact (w.has_rank c.ranked c.schedule y q).2.mono fun _ h => (mem_filter.mp h).2

theorem Scanned.aim (p : Scanned u s d₀ T t e j m l) (b : BoundaryMap y d₀ s g₁) :
    Aim (writtenSet d₀.L) (Guide.prior d₀.order n)
      (y.guide.layout d₀.L d₀.order n Fin.val) (fun i => g₁ i.val)
      (stay y d₀) (sorted (extrasOf y d₀)) (Log.handle (fileOf s)) := by
  have h (i) : i ∈ sorted (extrasOf y d₀) ↔ i ∈ extrasOf y d₀ := by
    rw [← List.mem_toFinset,sorted_set]
  refine ⟨fun i a t => (mem_sdiff.mp t).2 ((h i).mp a),ordered _,
    by rw [sorted_set,unite]; exact p.distinct y,?_⟩
  intro i a
  have u := (h _).mp a
  obtain ⟨k,f,r,g⟩ := b _ u
  refine ⟨k,f,r,?_,?_,?_⟩
  · intro z v
    rw [← p.stable y v,Guide.prior_lt,layout_added y u,g]
    exact (end_of_left i).symm
  · intro z v q
    rw [layout_added y ((h _).mp v),layout_added y u,Guide.prior,g,left_of_end,ordered_tie q]
  intro z _
  rw [← not_lt,Guide.prior_lt,not_lt,layout_added y u,Guide.prior,g,left_of_end]

/-! Absolute ranks need not be materialized to represent the next normalized order. Both sides retain their physical color. -/
section

theorem relate (h : i ∈ y.ranksIn) (l : i' ∈ y.ranksIn) :
    y.guide.layout d₀.L d₀.order n Fin.val i < y.guide.layout d₀.L d₀.order n Fin.val i' ↔
    w.nextOrder y d₀ i < w.nextOrder y d₀ i' := by
  rw [← y.rekey_lt (mem_filter.mp h).2 (mem_filter.mp l).2,nextOrder]
  generalize y.rekey _ = r
  refine ⟨fun a => compact_strict a,fun a => ?_⟩
  by_contra! z
  exact a.not_ge (card_le_card (fun _ g => mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp g).2.trans_le z⟩))

theorem color_eq (i : Fin n) : y.dye i = decide (i.val < x.1.1.1.1.1.2) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact y.side_of_row i

def renewTasks (n m : ℕ) (s : Pause F) (g : Mem ℕ) (r a : Log.Renew.Queue) :=
  tasks (depthOf s) n m (fileOf s) g r a

structure Queued (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (s : Pause F)
    (r a : Log.Renew.Queue) (g : Mem ℕ) : Prop where
  dropped : Log.Renew.ids r = axes (dropList y v)
  inserted : Log.Renew.ids a = axes (extrasOf y v)
  positions : BoundaryMap y v s g

variable {rQ aQ : Log.Renew.Queue} {prog : Code F Log.Renew.Batch Log.Book}

theorem Scanned.renew (p : Scanned u s d₀ T t e j m l) (f : Log.Renew.Works prog C)
    (q : Queued y d₀ s rQ aQ g₁)
    (h : n ≤ 2^depthOf s) (r : (fileOf s).1.2 + #(extrasOf y d₀) ≤ OrderTree.limit (depthOf s)) :
    let z := (Log.Renew.chain prog).run (renewTasks n x.1.1.1.1.1.2 s g₁ rQ aQ)
    ∃ U, Log.Shows (depthOf s) U z.1 y.dye y.ranksIn (w.nextOrder y d₀) ∧
      z.1.1.2 = (fileOf s).1.2 + #(extrasOf y d₀) ∧
      z.2 + C*prepay (depthOf s) U ≤
        C*(Log.Renew.amount (depthOf s) rQ.1 aQ.1 + prepay (depthOf s) T) := by
  obtain ⟨V,b,z⟩ := f.refresh h (color_eq y) q.dropped q.inserted (p.priors y)
    (p.stays y) (fun _ => p.stable y) (p.aim y q.positions) r
  rw [unite] at b
  exact ⟨V,b.restrict_order (fun _ a _ l => relate y a l),z⟩

end

end

end NR53.Front.Look.ScanEnv
