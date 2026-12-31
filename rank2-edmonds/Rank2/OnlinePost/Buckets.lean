import Rank2.UniformForest.Enumerate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest UniformForest UniformForest.Slots UniformDense

open scoped Classical


namespace Buckets
variable {p n : ℕ}

/-- Two passes suffice. The first groups source positions by terminal,
the second lists the occupied terminals in increasing order. -/
structure Pair (n p : ℕ) where
  rows : Book n p
  active : Book p 1

structure Correct (f : Fin n → Fin p) (x : Pair n p) : Prop where
  rows : x.rows.Valid
  active : x.active.Valid
  sent : ∀ i, x.rows.owners.get i = some (f i)
  used : ∀ j, x.active.owners.get j = some 0 ↔ 0 < x.rows.count j

def bucket (n p : ℕ) (f : Fin n → Fin p) : Run (Pair n p) :=
  pass (fill (n:=n) fun i => Run.step (some (f i)) 128) fun u =>
  pass (build u) fun a =>
  pass (fill (n:=p) (α:=Option (Fin 1)) fun j =>
    Run.step (if 0 < a.count j then some 0 else none) 32) fun v =>
  pass (build v) fun b =>
    .step ⟨a,b⟩ 16

theorem bucket_ok (n p : ℕ) (f : Fin n → Fin p) :
    Post (bucket n p f) (320*(n+p+1)) 0 (Correct f) := by
  unfold bucket
  refine Post.mono (b:=0) (w:=fillW n 128+4+(buildW n p+4+(fillW p 32+4+(buildW p 1+4+16)))) ?_ ?_ le_rfl
  · refine (fill_ok (P:=fun i z => z = some (f i)) (b:=0) (w:=128)
      fun _ => ⟨rfl,le_rfl,le_rfl⟩).pass (b':=0) ?_
    intro u hu
    refine (build_ok u).pass (b':=0) ?_
    intro a ha
    refine (fill_ok (P:=fun j z => z = if 0 < a.count j then some 0 else none)
      (b:=0) (w:=32) fun _ => ⟨rfl,le_rfl,le_rfl⟩).pass (b':=0) ?_
    intro v hv
    refine (build_ok v).pass (b':=0) (w':=16) ?_
    intro b hb
    refine ⟨⟨ha.2,hb.2,?_,?_⟩,le_rfl,le_rfl⟩
    · intro i
      change a.owners.get i = _
      rw [ha.1,hu i]
    · intro j
      change b.owners.get j = some 0 ↔ 0 < a.count j
      rw [hb.1,hv j]
      split <;> simp [*]
  · unfold fillW buildW
    omega

namespace Correct
variable {f : Fin n → Fin p} {x : Pair n p}

theorem member (h : Correct f x) (j : Fin p) :
    x.active.owners.get j = some 0 ↔ j ∈ Finset.univ.image f := by
  rw [h.used]
  constructor
  · intro hj
    apply Finset.mem_image.mpr
    let i := h.rows.point j ⟨0,hj⟩
    refine ⟨i,Finset.mem_univ _,Option.some.inj ?_⟩
    rw [← h.sent i]
    exact (h.rows.belongs ..).1
  · intro hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,_⟩ := h.rows.occurrence _ (h.sent i)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt

theorem count (h : Correct f x) :
    x.active.count 0 = (Finset.univ.image f).card := by
  have h₀ := h.active.cardinal 0 (s:=fun j => decide (j ∈ Finset.univ.image f))
    (fun j => (h.member j).trans decide_eq_true_iff.symm)
  rw [h₀]
  apply congrArg Finset.card
  ext i
  simp

theorem unique (h : Correct f x) :
    x.active.count 0 = n ↔ Function.Injective f := by
  rw [h.count]
  have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [show (Finset.univ.image f).card = n ↔
      (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card from by rw [hn]]
  rw [Finset.card_image_iff]
  simp

def position (h : Correct f x) (i : Fin (x.active.count 0)) : Fin n :=
  h.rows.point (h.active.point 0 i) ⟨0,(h.used _).mp (h.active.belongs 0 i).1⟩

theorem value (h : Correct f x) (i : Fin (x.active.count 0)) :
    f (h.position i) = h.active.point 0 i := by
  apply Option.some.inj
  rw [← h.sent]
  exact (h.rows.belongs ..).1
end Correct

end Buckets
end Rank2.OnlinePost
