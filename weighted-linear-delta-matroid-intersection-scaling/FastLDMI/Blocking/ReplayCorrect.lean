import FastLDMI.Blocking.ReplayRead
import FastLDMI.Blocking.Instance

/-! Correctness of replay for a regular selected set, and for every
direction actually retained by a local sweep. -/
namespace FastLDMI.Blocking.Layers
variable {U X K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq X]
  {G : Records U K} {v : U → Word X K} {o : U} {a : ℤ} {e : Entry U X K}

theorem Realized.distinct (r : Realized G o v a e) : (Replay.rewind G.m e.2).Nodup := by
  apply Replay.distinct
  rw [(Replay.rewind_spec ..).1,(Replay.rewind_spec ..).2]
  have := r.length
  have := r.count
  omega
end FastLDMI.Blocking.Layers

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}


open Blocking.Replay

variable {Q : Finset U} {w : List U} {o : U} {m : ℕ}
    {p : Places U (V T I R)} {G : Records U K}
    {L : List (Shelf U (V T I R) K)} {e : Entry U (V T I R) K}

abbrev decoded (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U) :=
  recover q.exitLabel (outlet F d P H B q) (Layout.items q)

abbrev pathDecoder (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U) :=
  decoded F d P H B q ∘ rewind q.mate

namespace Indexed
variable (r : Indexed F d P H B q)
include r

omit [Fintype R] in
theorem selected (a : (rungs F d P H B q).Closed w.toFinset) :
    i' ∈ w.filter (tail q.exitLabel (outlet F d P H B q) (flag w.toFinset)) ↔
      ∃ c, (rungs F d P H B q).Last w.toFinset c i' := by
  rw [List.mem_filter]
  refine ⟨fun b => (final_iff r a (List.mem_toFinset.mpr b.1)).mp b.2,fun b => ?_⟩
  obtain ⟨_,h⟩ := b
  exact ⟨List.mem_toFinset.mp h.mem,(final_iff r a h.mem).mpr ⟨_,h⟩⟩

theorem agreement (a : (rungs F d P H B q).Closed w.toFinset) :
    (decoded F d P H B q w).toFinset =
      harvest (rungs F d P H B q) (Layout.claim q) w.toFinset := by
  ext i
  simp only [decoded,recover,List.mem_toFinset,List.mem_flatMap,r.selected a,harvest_mem,
    Layout.claim]
  grind

theorem recovered (t : Truth M F d P u) (z : Ready F d P u B)
    (w' : w.Nodup)
    (a : Earned P u (rungs F d P H B q) (Layout.copy q) (Layout.claim q) w.toFinset) :
    (decoded F d P H B q w).Nodup := by
  rw [decoded,recover,List.nodup_flatMap]
  refine ⟨fun i _ => r.items_unique i t z,(w'.filter _).pairwise_of_forall_ne ?_⟩
  intro i hi j hj ne b u v
  obtain ⟨x,p⟩ := (r.selected a.toClosed).mp hi
  obtain ⟨y,m⟩ := (r.selected a.toClosed).mp hj
  have left := crew_mem.mp ((a.lastOK p).1 (List.mem_toFinset.mpr u))
  have right := crew_mem.mp ((a.lastOK m).1 (List.mem_toFinset.mpr v))
  have eq := t.unique (blocks_mem.mp p.block.1).2.2.2 (blocks_mem.mp m.block.1).2.2.2 left right
  subst y
  exact ne (p.unique a.toClosed m)

theorem replay (t : Truth M F d P u) (z : Ready F d P u B)
    (s : Capsule M F d P H u (rungs F d P H B q) p G
      (Layout.copy q) (Layout.claim q) a o m)
    (b : Rack G o (Layout.copy q) (G.g o) (height G o m) L)
    (same : G.m = q.mate) :
    Replay (rungs F d P H B q) G (Layout.claim q) L (pathDecoder F d P H B q) := by
  constructor
  · intro e y
    obtain ⟨_,m,h⟩ := List.mem_flatMap.mp y
    have n := ((b.valid m).1.realized _ h).distinct
    unfold pathDecoder
    rw [Function.comp_apply,← same]
    apply r.recovered t z n
    rw [(rewind_spec ..).1]
    exact (s.entry b y).1
  intro e y
  have d' := (s.entry b y).1.toClosed
  unfold pathDecoder
  rw [Function.comp_apply,← same,r.agreement (by rw [(rewind_spec ..).1]; exact d'),
    (rewind_spec ..).1]

end Indexed
end
end FastLDMI.Blocking.Regions
