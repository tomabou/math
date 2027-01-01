import FastLDMI.Global.Finder.Address

/-! # Indexing the opaque prepared search entirely by physical rows -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

namespace Shelf
variable {g : V → G} {h : Heads g} (v : Shelf h K)

theorem track_high (i : Axes T V) :
    v.slots.track.high i = v.ranking.toTrack.high i := by
  rcases i with _|(_|_) <;> rfl

theorem track_arrow (i j : Axes T V) :
    v.slots.track.arrow (K := K) i j = v.ranking.toTrack.arrow i j := by
  have follows (a b : V) : v.slots.track.follows a b ↔ v.ranking.toTrack.follows a b :=
    and_congr (Port.hub_eq h) Iff.rfl
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> try rfl
  simp only [Track.arrow,follows]

theorem top (d : Finset V) :
    v.slots.track.top d = v.ranking.toTrack.top d := by
  have same (a b : V) : v.slots.track.group a = v.slots.track.group b ↔
      v.ranking.group a = v.ranking.group b := Port.hub_eq h
  ext i
  simp only [Track.top,mem_filter,same]
  rfl

end Shelf

def rearrange (u : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K) :=
  u.track.wire (u.expose B)

theorem rearranged : rearrange s.slots (dense s) = wire s := by
  unfold rearrange wire
  rw [expose]
  funext i j
  rw [Track.wire,Track.wire,s.track_high i,s.track_high j,s.track_arrow i j,s.track_arrow j i]

end
end FastLDMI.Global.Finder
