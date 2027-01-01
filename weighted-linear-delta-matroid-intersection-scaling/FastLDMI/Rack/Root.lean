import FastLDMI.Rack.Frame
import FastLDMI.Hunt.Bins
import FastLDMI.Isle.Scene

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Rack
open Pulse
noncomputable section
variable {V K U : Type} [DecidableEq V] {n k t : ℕ} {C J : Finset V} {l : List V} {i j h : V}

open Hunt.Code
variable [Fintype V] [Field K] {p : V → V → Pulse K}

def materialize (v : Axis V) (C : Finset V) (m : V → V) (h : V) (p : V → V → Pulse K) := do
  let l ← collect v C
  let i ← largest v m l h
  let J ← smaller v m C i
  frame v C J p

structure Across (C : Finset V) (m : V → V) (M : Matrix V V K) : Prop where
  support : ∀ {i j}, M i j ≠ 0 → i ∈ C ∧ j ∈ C
  between : ∀ {i j}, m i = m j → M i j = 0

variable {m : V → V} {M : Matrix V V K}

theorem Across.frame (a : Across C m M) (h : V) : Frame C (light m C h) M := by
  intro i j e
  obtain ⟨v,w⟩ := a.support e
  exact ⟨v,w,by
    by_cases b : m i = h
    · right; exact mem_filter.mpr ⟨w,fun u => e (a.between (b.trans u.symm))⟩
    exact .inl (mem_filter.mpr ⟨v,b⟩)⟩

theorem materialize_val (v : Axis V) (h : V) (a : Across C m M)
    (e : ∀ i j, (p i j).val = M i j) :
    (materialize v C m h p).val = M := by
  simp only [materialize,bind_val,smaller_val]
  exact frame_val v (a.frame _) e

theorem materialize_le (v : Axis V) (C : Finset V) (m : V → V) (h : V)
    (t : ∀ i j, (p i j).time ≤ n) :
    (materialize v C m h p).time ≤ (400+2*(n+32))*(v.len+1+pairs m C) := by
  let i := (largest v m (collect v C).val h).val
  have a := light_pairs (largest_ok v m (order_collect v C) h)
  have g := (frame_le v C (light m C i) t).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left a _))
  simp only [materialize,bind_time,smaller_val]
  have b := collect_le v C
  have c := largest_le v m (order_collect v C) h
  have d := smaller_le v m C i
  dsimp [i] at d g
  rw [Nat.add_mul 400]
  rw [Nat.add_mul 200] at g
  omega

open Arbor Isle
theorem across {P : Input V K} {x : Store V K} {L : Matrix V V K}
    (z : Scene P C x L) : Across C x.m x.B := by
  refine ⟨?_,fun e => z.forest.between trivial trivial e⟩
  intro i j n; by_contra r; exact n (z.masked (not_and_or.mp r))


end
end FastLDMI.Rack
