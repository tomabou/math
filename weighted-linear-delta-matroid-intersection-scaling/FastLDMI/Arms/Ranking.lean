import FastLDMI.Arms.Collapse

/-! # Encoding an ordered choice by the last label of a prefix

Some ordinary labels can be padding at otherwise empty levels. They
can occur inside a prefix but cannot stand for its final choice.
-/
open Finset
namespace FastLDMI.Arms

structure Ranking (G L : Type) (J : G → Type) extends Track G L where
  key : ∀ i, J i → Option L
  blank : ∀ i, J i
  zero : ∀ i, key i (blank i) = none
  distinct : ∀ i, Function.Injective (key i)
  local_key : ∀ i u x, key i u = some x → group x = i
  filled : ∀ x k, k < level x → ∃ y, group y = group x ∧ level y = k

namespace Ranking
variable {G L : Type} {J : G → Type} (a : Ranking G L J)
    (j : ∀ i, J i)

def height (i : G) (u : J i) :=
  match a.key i u with
  | none => 0
  | some x => a.level x + 1

def ends (x : L) := a.key (a.group x) (j (a.group x)) = some x

def can (x : L) := a.ends j x ∨ a.level x + 1 < a.height (a.group x) (j (a.group x))

def live (x : L) := ∃ u, a.key (a.group x) u = some x

def Up (k : ∀ i, J i) :=
  ∀ i, j i = k i ∨ a.height i (j i) < a.height i (k i)

variable {a j} {i : G} {x y : L} {k : ∀ i, J i}

theorem chosen (e : a.key i (j i) = some x) : a.ends j x := by
  unfold ends; rwa [a.local_key _ _ _ e]

theorem reaches (e : a.key i (j i) = some x) :
    a.height i (j i) = a.level x + 1 := by rw [height,e]

theorem ends.height_eq (m : a.ends j x) :
    a.height (a.group x) (j (a.group x)) = a.level x + 1 := reaches m

theorem ends.unique (m : a.ends j x) (n : a.ends j y) (g : a.group x = a.group y) : x = y := by
  unfold ends at m n
  rw [g] at m
  exact Option.some.inj (m.symm.trans n)

theorem can.le (m : a.can j x) : a.level x + 1 ≤ a.height (a.group x) (j (a.group x)) := by
  rcases m with e|e
  · exact e.height_eq.ge
  exact e.le

theorem can.lower (m : a.can j x) (p : a.toTrack.follows x y) : a.can j y := by
  right
  rw [← p.1,← p.2]
  exact Nat.lt_of_succ_le m.le

theorem can.rise (m : a.can j x) (h : a.Up j k) : a.can k x := by
  rcases h (a.group x) with e|e
  · unfold can ends at m ⊢
    rwa [←e]
  exact Or.inr (lt_of_le_of_lt m.le e)

variable [DecidableEq G] {d : Finset L}

def Encoded (a : Ranking G L J) (d : Finset L) (j : ∀ i, J i) :=
  ∀ x, x ∈ a.toTrack.top d ↔ a.ends j x

theorem Encoded.can (e : a.Encoded d j) (m : x ∈ d) : a.can j x := by
  by_cases b : x ∈ a.toTrack.top d
  · exact .inl ((e x).mp b)
  obtain ⟨y,n,g⟩ := Track.top_exists m a.toTrack
  have hi := ((e y).mp n).height_eq
  right
  rw [← g,hi]
  have le := (Track.mem_top.mp n).2 x m g.symm
  exact Nat.succ_lt_succ (lt_of_le_of_ne le (by
    intro h
    apply b
    exact Track.mem_top.mpr ⟨m,fun z a₁ e₁ =>
      ((Track.mem_top.mp n).2 z a₁ (e₁.trans g.symm)).trans_eq h.symm⟩))

theorem Encoded.unique (e : a.Encoded d j) (f : a.Encoded d k) : j = k := by
  funext i
  apply a.distinct i
  cases p : a.key i (j i) with
  | none =>
    cases q : a.key i (k i) with
    | none => rfl
    | some x =>
      have hit := (e x).mp ((f x).mpr (chosen q))
      unfold ends at hit
      rw [a.local_key i _ _ q,p] at hit
      contradiction
  | some x =>
    have hit := (f x).mp ((e x).mpr (chosen p))
    unfold ends at hit
    rw [a.local_key i _ _ p] at hit
    exact hit.symm

theorem decode (p : a.toTrack.Prefix d) (valid : ∀ x ∈ a.toTrack.top d, a.live x) :
    ∃ j, a.Encoded d j := by
  classical
  have one (i : G) : ∃ u, ∀ x, a.group x = i →
      (x ∈ a.toTrack.top d ↔ a.key i u = some x) := by
    by_cases b : ∃ x ∈ a.toTrack.top d, a.group x = i
    · obtain ⟨x,m,rfl⟩ := b
      obtain ⟨u,h⟩ := valid x m
      refine ⟨u,fun y g => ?_⟩
      rw [h,Option.some.injEq]
      exact ⟨fun n => p.top_unique m n g.symm,fun t => t ▸ m⟩
    exact ⟨a.blank i,fun x g => by
      rw [a.zero]
      exact ⟨fun m => (b ⟨x,m,g⟩).elim,fun no => by contradiction⟩⟩
  choose j h using one
  exact ⟨j,fun x => h _ _ rfl⟩

end Ranking
end FastLDMI.Arms
