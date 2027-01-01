import FastLDMI.Window.Gain.Square

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

def full (D : Motion.Decision V K) := univ.filter fun i => D.mode i = .full

@[simp] theorem mem_full : i ∈ full D ↔ D.mode i = .full := by simp [full]

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem group_full : Closed D.group (· ∈ full D) :=
  fun _ _ e => by simp only [mem_full,z₀.same e]

theorem old_full : Closed x.m (· ∈ full D) :=
  fun _ _ e => group_full z₀ (Patch.refine z₀ e)

theorem next_full : Closed (rename x D) (· ∈ full D) :=
  fun _ _ e => group_full z₀ (z₀.rename_iff.mp e)

theorem released_full : Closed (Patch.move P.mate x D u).m (· ∈ full D) := by
  intro i j e
  apply next_full z₀
  by_contra t
  exact (Patch.pending z₀).apart t e

theorem no_open (p : i ∈ full D) :
    (Patch.move P.mate x D u).m i = D.group i := by
  apply Eq.trans (Patch.live (Patch.pending z₀) (Patch.closed_full z₀ (mem_full.mp p))).1
  exact if_pos (mem_full.mp p)

theorem joins_mark (p : h ∈ Motor.joins x.m D) :
    h ∈ roots (full D) D.group := by
  have a := Motor.joins_iff.mp p
  obtain ⟨i,y,_⟩ := id a
  have e : D.group h = h := by rw [← y,z₀.consistent]
  exact root.mpr ⟨mem_full.mpr (by by_contra t; exact Patch.flat z₀ t e a),e⟩

theorem growth : Splits (full D) D.group x.m (Motor.joins x.m D) := by
  have a : Region (full D) D.group x.m :=
    ⟨group_full z₀,z₀.consistent,fun _ => z₀.old.fixed _ trivial,fun _ _ => Patch.refine z₀⟩
  refine ⟨a,fun _ => joins_mark z₀,?_⟩
  intro h q
  obtain ⟨i,y,s⟩ := Motor.joins_iff.mp q
  exact a.split_count (family_mem.mpr y) (family_mem.mpr (root.mp (joins_mark z₀ q)).2) s

theorem absorbed :
    (Motor.consumed x.m D).card ≤ 2 * bill (full D) D.group x.m := by
  apply le_trans _ (growth z₀).used
  refine card_le_card fun i p => ?_
  obtain ⟨m,w⟩ := Motor.mem_consumed.mp p
  have y := (root.mp (joins_mark z₀ w)).1
  exact mem_filter.mpr ⟨(group_full z₀ (z₀.consistent i)).mp y,m,w⟩

end Gain

end
end FastLDMI.Gliding
