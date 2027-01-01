import FastLDMI.Crossing.Bij

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

variable (w : Unroll.Path P U s)
theorem inside_eq (d : (w.x a.succ.val).m i = (w.x a.succ.val).m j) :
    i ∈ (s a).scope ↔ j ∈ (s a).scope := by
  rw [Fin.val_succ] at d
  rw [(w.step a).scope,(w.step a).scope,d]

include w in
theorem same_fan (t : b ≤ a) (d : change s b i j ≠ 0) :
    i ∈ (s a).scope ↔ j ∈ (s a).scope :=
  inside_eq w (w.later (post w d) (Nat.succ_le_succ t) a.isLt)

theorem same_meet (t : n < a.succ) (d : atTime w i j = n) :
    i ∈ (s a).scope ↔ j ∈ (s a).scope :=
  inside_eq w (same_bridge w i j (by rw [d]; exact t))

namespace Pass
variable {w} (r : Pass w Z m)
include r

theorem lower_closed (h : lower b i ∈ side s a) : m (lower b i) ∈ side s a := by
  obtain ⟨t,g⟩ := low_side.mp h
  rcases r.lower_at b i with u|⟨j,u,v⟩
  · rw [u]; exact high_side.mpr ⟨Fin.succ_le_succ_iff.mpr t,g⟩
  rw [u]; exact high_side.mpr ⟨Fin.castSucc_lt_succ.le.trans (Fin.succ_le_succ_iff.mpr t),
    (same_fan (w:=w) t v).mp g⟩

theorem open_high (h : high n i ∈ chosen Z) (d : high n i ∈ side s a)
    (g : m (high n i) ∉ side s a) : i ∈ live m Z n := by
  obtain ⟨t,p⟩ := high_side.mp d
  refine live_iff.mpr ⟨h,?_⟩
  intro b e u
  apply g
  rw [u,low_side]
  exact ⟨Fin.succ_le_succ_iff.mp (e ▸ t),p⟩

theorem top (h : i ∈ live m Z n) (d : high n i ∈ side s a) (g : m (high n i) ∉ side s a) :
    n = a.succ := by
  obtain ⟨t,p⟩ := high_side.mp d
  refine t.eq_or_lt.resolve_right ?_
  intro v
  apply g
  rcases r.out h with ⟨j,f,u,_⟩|⟨b,e,j,f,u⟩
  · rw [f,high_side]
    exact ⟨t,(same_meet w v u).mp p⟩
  have y : b ≤ a := by rw [e] at v; exact Nat.le_of_lt_succ v
  rw [f,low_side]
  exact ⟨y,(same_fan (w:=w) y u).mpr p⟩

theorem through (h : Mark s Z a) : (live m Z a.succ ∩ (s a).scope).Nonempty := by
  obtain ⟨x,t,d,g⟩ := r.cross _ h
  rcases x with x|⟨b,i⟩
  · have e : inl x = high (time x) (label x) := congrArg inl (site_at _).symm
    rw [e] at t d g
    have u := r.open_high t d g
    have v := r.top u d g
    exact ⟨_,mem_inter.mpr ⟨v ▸ u,(high_side.mp d).2⟩⟩
  exact (g (r.lower_closed (b:=b) (i:=i) d)).elim

end Pass


end
end FastLDMI.Crossing
