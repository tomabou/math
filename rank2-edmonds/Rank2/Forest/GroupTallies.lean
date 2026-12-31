import Rank2.Forest.GroupRead
import Rank2.Forest.CapFlags
import Rank2.Forest.Donor

/-! A histogram from one component label per vertex. These labels
already specify the current partition. No multiplicities or ordering
of the components are given to the tallying program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace GroupWrite

variable {I J K : Type} {A : Wire} [Fintype J] [DecidableEq J]

def tally (o : I → Option J) (l : List I) (j : J) :=
  (l.filter fun i => decide (o i = some j)).length

def increment (t : Option J) : Code (Both A (Directory J)) (Directory J) :=
  .cond (.flag t.isSome)
    (match t with
     | none => .snd
     | some j => .write .snd (.addr j) (.plus (.atIdx .snd j) (.number 1)))
    .snd

def counts (o : I → Option J) : List I → Code A (Directory J)
  | [] => .tab fun _ => .number 0
  | i::l => .keep (counts o l) (increment (o i))

variable [Field K] [DecidableEq K]

theorem increment_at (h₀ : K → ℕ) (x : A K) (o : I → Option J) (i : I) (l : List I) :
    Meets ((increment (o i)).run h₀ (x,tally o l)) (tally o (i::l)) 8 0 := by
  cases he : o i with
  | none =>
    have hu : tally o (i::l) = tally o l := by funext j; simp [tally,he]
    rw [hu]
    exact ⟨rfl,(by decide : 2 ≤ 8),le_rfl⟩
  | some j =>
    have hu : tally o (i::l) = Function.update (tally o l) j (tally o l j+1) := by
      funext k
      by_cases hk : k = j
      · subst k; simp [tally,he]
      simp [tally,he,hk,Ne.symm hk]
    rw [hu]
    exact ⟨rfl,le_rfl,le_rfl⟩

theorem increment_ok (g : Gauge K) (x : A K) (o : I → Option J) (i : I) (l : List I) :
    Meets ((increment (o i)).run (height g) (x,tally o l)) (tally o (i::l)) 8 0 :=
  increment_at (height g) x o i l

theorem counts_at (h₀ : K → ℕ) (x : A K) (o : I → Option J) (l : List I) :
    Meets ((counts o l).run h₀ x) (tally o l) (Fintype.card J*3+l.length*8) 0 := by
  induction l with
  | nil => exact Code.tab_meets (w:=1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  | cons i l ih =>
    exact (keep_meets ih (increment_at h₀ x o i l)).weaken
      (by rw [List.length_cons,Nat.succ_mul,Nat.add_assoc]) le_rfl

theorem counts_ok (g : Gauge K) (x : A K) (o : I → Option J) (l : List I) :
    Meets ((counts o l).run (height g) x) (tally o l) (Fintype.card J*3+l.length*8) 0 :=
  counts_at (height g) x o l

variable {m p : ℕ}

def record (Y : Memory m p) (i : Fin m) : Option Y.nodes :=
  if h : Y.forest.active i then some (Y.cover.owner i h) else none

theorem record_iff (Y : Memory m p) (i : Fin m) (j : Y.nodes) :
    record Y i = some j ↔ Y.forest.set j i = true := by
  constructor
  · intro h
    unfold record at h
    split at h
    · next ht => exact Option.some.inj h ▸ Y.cover.owner_mem i ht
    contradiction
  intro h
  have ht := Y.cover.inside j i h
  rw [record,dite_eq_left ht,Y.cover.unique (Y.cover.owner_mem i ht) h]

def sizes (Y : Memory m p) : Code A (Directory Y.nodes) :=
  counts (record Y) Finset.univ.toList

def size (Y : Memory m p) (j : Y.nodes) := count (Y.forest.set j)

theorem sizes_at (h₀ : K → ℕ) (x : A K) (Y : Memory m p) :
    Meets ((sizes Y).run h₀ x) (size Y) (11*m) 0 := by
  have ht : tally (record Y) Finset.univ.toList = size Y := by
    funext j
    have he : (fun i => decide (record Y i = some j)) = Y.forest.set j := by
      funext i
      exact Bool.eq_iff_iff.mpr (by simp [record_iff])
    rw [tally,he]
    exact (CapList.flagged_size _).symm
  rw [←ht]
  refine (counts_at h₀ x (record Y) Finset.univ.toList).weaken ?_ le_rfl
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have hh : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  omega

theorem sizes_ok (g : Gauge K) (x : A K) (Y : Memory m p) :
    Meets ((sizes Y).run (height g) x) (size Y) (11*m) 0 :=
  sizes_at (height g) x Y

end GroupWrite
end Rank2.Forest
