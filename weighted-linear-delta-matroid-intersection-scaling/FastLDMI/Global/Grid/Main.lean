import FastLDMI.Global.Grid.Grow

/-! # Quadratic construction of the distance labels -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

def grid (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K) (i : T) := do
  let x ← init a b S i
  let l ← ref a.indices
  let y ← Pulse.walk (grow a b S) x l
  Pulse.snd y

def cost (w d : ℕ) := 27 + w*7 + d*(22+w*46) + w*(64+w*56+d*58)

theorem grid_le (a : Axis W) (b : Axis (Axes T I)) (S : Initial T W I K) (i : T) :
    (grid a b S i).time ≤ cost a.len b.len := by
  have z := init_time a b S i
  have e := Pulse.walk_le (grow_le a b S) (init a b S i).val a.indices
  simp only [grid,bind_time,bind_val,ref_time,ref_val,Pulse.snd,cost,Axis.len] at *
  rw [show 57+a.indices.length*56+b.indices.length*58+7 =
    64+a.indices.length*56+b.indices.length*58 from by omega] at e
  omega

theorem cost_le {d a : ℕ} (p : 0 < n) (x : a ≤ 2*n) (y : d ≤ n) :
    cost a d ≤ 700*n^2 := by
  refine le_trans (show cost a d ≤ cost (2*n) n from by unfold cost; gcongr) ?_
  have q := Nat.le_self_pow (by decide : 2 ≠ 0) n
  unfold cost
  nlinarith

theorem grid_valid (a : Axis W) (b : Axis (Axes T I)) (h : S.tree.Shape) (i : T) :
    ∀ j v, v ∈ S.tree.verts → (grid a b S i).val j v = Mount.distances S j v := by
  let x := (init a b S i).val
  let y := (Pulse.walk (grow a b S) x a.indices).val
  obtain ⟨e,c⟩ := all_ok a b h (h.placed i) (initial_reached a b S i) a.indices
  have q : (missing S.tree x.1).card ≤ a.indices.length := by
    have p : S.tree.verts ⊆ a.indices.toFinset := fun i _ => List.mem_toFinset.mpr (a.contains _)
    exact ((card_le_card (filter_subset ..)).trans (card_le_card p)).trans (List.toFinset_card_le _)
  have k : missing S.tree y.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (c.trans (Nat.sub_eq_zero_of_le q).le))
  intro j v g
  have z : y.1 v = true := by
    cases r : y.1 v with
    | true => rfl
    | false =>
      have t : v ∈ missing S.tree y.1 := mem_filter.mpr ⟨g,r⟩
      rw [k] at t
      exact False.elim (notMem_empty _ t)
  exact e.exact j v z

theorem grid_sites (a : Axis W) (b : Axis (Axes T I)) (h : S.tree.Shape) (i : T) :
    sites (twice S.tree) (grid a b S i).val = sites (twice S.tree) (Mount.distances S) :=
  funext fun j => same_iff.mpr (grid_valid a b h i j)

theorem grid_frame (a : Axis W) (b : Axis (Axes T I)) (h : S.tree.Shape) (i : T)
    (t : Finset T) : Grid (twice S.tree) t (grid a b S i).val := by
  have e := grid_valid a b h i
  have v := Mount.Cert.grid S t
  refine ⟨fun j => ⟨?_,?_⟩,fun j u => (e _ _ (h.placed j)).trans (v.live _ u)⟩
  · intro x c y d; rw [e j _ c,e j _ d]; exact (v.label j).upper c d
  intro x c y d; rw [e j _ c,e j _ d]; exact (v.label j).lower c d

end
end FastLDMI.Global.Spans
