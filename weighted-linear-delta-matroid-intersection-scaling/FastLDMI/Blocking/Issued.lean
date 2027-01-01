import FastLDMI.Blocking.Directory
import FastLDMI.Blocking.Typed

/-! Assembly, with exact bounds on the number of local addresses. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


namespace Setup

variable (s : Setup S B n L a₀ b₀)
include s
local notation "rows" => plate a₀ b₀ n L

theorem room (w : c ∈ B) : n c ≤ (rows).length := by
  rw [plate_size]
  have b : n c ≤ (b₀.map n).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ((s.block c).mpr w))
  omega

omit s in
theorem tested (p : Slot V E) (i : Addr (rows).length) (a : reader rows i = some (p,false)) :
    p ∈ rows := (reader_mem false).mp ⟨_,a⟩

variable [DecidableEq V]

theorem supply_good : Good (supply rows) S B n L := by
  have d := one_key s.uniqueS s.uniqueB n L
  constructor
  · exact flip_twice _
  · exact fun _ _ _ e => reader_flip e
  · exact fun _ _ => directory_zero d
  · exact fun _ _ a => s.source.mp (tested _ _ a)
  · exact fun _ a => (reader_mem false).mpr (s.source.mpr a)
  · intro c k i
    constructor
    · intro h
      obtain ⟨w,t⟩ := s.step.mp (tested _ _ h)
      have e := (directory_succ (c := c) (k := k) (w := i) d).mpr ⟨t.trans_le (s.room w),h⟩
      exact ⟨w,t,by simp [supply,e]⟩
    rintro ⟨w,t,rfl⟩
    obtain ⟨j,h⟩ := (reader_mem false).mpr (s.step.mpr ⟨w,t⟩)
    have e := (directory_succ d).mpr ⟨t.trans_le (s.room w),h⟩
    simp [defined,supply,e,h]
  · exact fun _ _ _ _ a => s.leave.mp (tested _ _ a)
  · intro c w k t
    exact (reader_mem false).mpr (s.leave.mpr ⟨w,t,.inl rfl⟩)
  intro c w e t
  obtain ⟨m,u⟩ := s.bound _ w _ t
  exact (reader_mem false).mpr (s.leave.mpr
    ⟨w,by omega,.inr ⟨_,rfl,by rw [Nat.sub_add_cancel m]; exact t⟩⟩)

end Setup

end Deck
end
end FastLDMI.Blocking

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


abbrev Chart (d : ℕ) (B : Stock T I R K) (ss bb : List (V T I R)) :=
  Deck.plate ss bb (width d B) (packets d B)

variable {ss bb : List (V T I R)}

structure Listed (F : Frozen T I R K) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (ss bb : List (V T I R)) : Prop where
  src : ∀ c, c ∈ ss ↔ c ∈ dais H univ
  block : ∀ c, c ∈ bb ↔ c ∈ blocks F P H
  uniqueS : ss.Nodup
  uniqueB : bb.Nodup

namespace Listed

variable (l : Listed F P H ss bb)
include l

omit [Field K] [Fintype R] in
theorem sourceSet : ss.toFinset = dais H univ := by
  ext c; simp [l.src]

omit [Field K] [Fintype R] in
theorem blockSet : bb.toFinset = blocks F P H := by
  ext c; simp [l.block]

omit [Field K] [Fintype R] in
theorem length : ss.length ≤ H.card ∧ bb.length ≤ H.card := by
  rw [← List.toFinset_card_of_nodup l.uniqueS,← List.toFinset_card_of_nodup l.uniqueB,
    l.blockSet,l.sourceSet]
  exact ⟨card_le_card (fun _ a => (dais_mem.mp a).1),card_le_card (fun _ a => (blocks_mem.mp a).1)⟩

theorem setup (t : Truth M F d P u) (r : Ready F d P u B) :
    Deck.Setup (dais H univ) (blocks F P H) (width d B) (packets d B) ss bb :=
  ⟨l.src,l.block,l.uniqueS,l.uniqueB,fun _ m _ h =>
    ⟨((r.atBlock t.toRows m).valid _ h).positive,le_peak h⟩⟩

theorem indexed (t : Truth M F d P u) (r : Ready F d P u B) :
    Indexed F d P H B (Deck.supply (Chart d B ss bb)) := (l.setup t r).supply_good

theorem costs (f : Focus M F d P H) (t : Truth M F d P u) (r : Ready F d P u B) :
    (bb.map (width d B)).sum ≤ H.card ∧
    (bb.map fun c => (packets d B c).length).sum ≤ H.card := by
  rw [← List.sum_toFinset _ l.uniqueB,← List.sum_toFinset _ l.uniqueB,l.blockSet]
  constructor
  · apply le_trans _ f.sizes
    exact sum_le_sum fun _ m => (r.atBlock t.toRows m).size.trans (crew_le ..)
  apply le_trans _ f.sizes
  exact sum_le_sum fun _ m => (r.atBlock t.toRows m).bound

theorem bounded (f : Focus M F d P H) (t : Truth M F d P u) (r : Ready F d P u B) :
    (Chart d B ss bb).length ≤ 4*H.card := by
  rw [Chart,Deck.plate_size]
  obtain ⟨a,b⟩ := l.costs f t r
  have h := l.length.1
  omega

end Listed

end
end FastLDMI.Blocking.Regions
