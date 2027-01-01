import FastLDMI.Coast.Closed

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


/-- The designated star. Its arm list is in preferred order. -/
structure Fielding (h q : V → V) (B : Matrix V V K) (H : Finset V) (p : V)
    (l r : List V) : Prop where
  pivot : p ∈ H
  fiber : ∀ i, i ∈ H ↔ h i = p
  fix : ∀ i, h (h i) = h i
  multiple : 2 ≤ l.length
  mirror : Mirror h q Hᶜ
  empty : ∀ i ∈ H, ∀ j ∈ H, B i j = 0
  row : Spoke.Row H (p :: l) r

variable {l r : List V}
namespace Fielding
variable (w : Fielding h q B H p l r)
include w

theorem fixed : h p = p := (w.fiber _).mp w.pivot

theorem whole : Whole h H := fun i n j e => (w.fiber _).mpr (e.trans ((w.fiber _).mp n))

theorem sub : Mirror h q (s \ H) := w.mirror.sub
  fun _ n => mem_compl.mpr (mem_sdiff.mp n).2

theorem mem : ∀ i, i ∈ l ↔ i ∈ H ∧ i ≠ p := by
  intro i
  have e := w.row.major i
  rw [List.mem_cons] at e
  refine ⟨fun n => ⟨e.mp (.inr n),fun a => ?_⟩,
    fun n => (e.mpr n.1).resolve_left n.2⟩
  exact (List.nodup_cons.mp w.row.long).1 (a ▸ n)

theorem exists_arm : ∃ i ∈ H, i ≠ p := by
  have e : 0 < l.length := lt_of_lt_of_le (by decide) w.multiple
  obtain ⟨i,n⟩ := List.length_pos_iff_exists_mem.mp e
  exact ⟨i,(w.mem i).mp n⟩

theorem paired (s : Finset V) : Gale.Paired h s := by
  intro i _
  by_cases n : i ∈ H
  · by_cases d : i = p
    · obtain ⟨j,y,z⟩ := w.exists_arm
      exact ⟨j,((w.fiber _).mp y).trans ((w.fiber _).mp n).symm,fun a => z (a.trans d)⟩
    exact ⟨p,w.fixed.trans ((w.fiber _).mp n).symm,Ne.symm d⟩
  exact w.mirror.paired _ (mem_compl.mpr n)

theorem simple : Simple h p := by
  intro i j b x y d
  have n : i ∈ Hᶜ := mem_compl.mpr (mt (w.fiber _).mp b)
  have m : j ∈ Hᶜ := mem_compl.mpr (fun a => b (d.trans ((w.fiber _).mp a)))
  have e := (w.mirror.fiber _ m i).mp d
  exact w.mirror.pair.arm_eq (by rw [← w.mirror.same _ m];exact y) (by
    rw [←w.mirror.same _ n];exact x) e

theorem setup (c : Calm h B s) (g : p ∈ s) :
    SetUp h B s (Star.unitVec K p) H (p::l) r := by
  obtain ⟨i,y,z⟩ := w.exists_arm
  refine ⟨c,⟨fun _ m _ n => ((w.fiber _).mp m).trans ((w.fiber _).mp n).symm,
    w.empty⟩,w.row,fun i _ => w.paired univ _ (mem_univ i),Or.inr ⟨p,w.simple,
    i,(w.fiber _).mp y,z,?_⟩⟩
  exact pair_seen c g w.fixed ((w.fiber _).mp y) z (w.empty _ w.pivot _ y)

end Fielding


end
end FastLDMI.Coast
