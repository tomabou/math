import FastLDMI.TS2.Glue.Rule

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

structure Bud (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop where
  off : Contained C X
  age : ∀ i, C i → X.height i = if i = h then 0 else 1
  payload : ∀ i j, C i → C j → (j ∈ X.output i ↔ i ≠ h)
  rows : ∀ i j, C i → C j → X.grade i j = (1 : Matrix V V K) i j

namespace Bud
variable (z : Bud C h q L X)
include z

theorem grade (s : Span C e) : X.grade.submatrix e e = 1 := by
  ext i j
  rw [submatrix_apply,z.rows _ _ (s.mem i) (s.mem j)]
  simp [Matrix.one_apply,s.inj.eq_iff]

theorem read (s : Span C e) (m : e k = h) : X.read e = leaf K k univ := by
  unfold Info.read leaf seed
  congr 1
  · split
    · rename_i w
      have u : Fintype.card U = 1 := by simpa [idle] using w
      obtain ⟨z,g⟩ := Fintype.card_eq_one_iff.mp u
      ext i; simp [(g i).trans (g k).symm]
    rfl
  · exact funext fun i => by simp [z.age _ (s.mem i),← m,s.inj.eq_iff]
  · rw [z.grade s]
    ext i j; simp [Star.delta,Matrix.one_apply,eq_comm]
  funext i; ext j
  by_cases g : i = k <;> simp [g,z.payload _ _ (s.mem _) (s.mem _),← m,s.inj.eq_iff]

theorem cheap (t : Span C e) : Cheap (X.read e) := by
  intro i _
  change X.height (e i) ≤ _
  rw [z.age _ (t.mem i)]
  split
  · exact Nat.zero_le _
  rename_i n
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(z.payload _ _ (t.mem _) (t.mem _)).mpr n⟩⟩

theorem pair (v : Alt P.mat) (d : Honest P) (p : Arbor.Pair P C h q L M A) :
    Done P C h q L X := by
  refine ⟨z.off,fun e => z.cheap e,?_⟩
  intro U _ _ e s k m
  rw [z.read s m]
  exact ⟨leaf_board ..,Finder.paired s m v d p⟩

theorem point (v : Alt P.mat) (d : Honest P) (p : OrdinaryPoint P C h L) :
    Done P C h q L X := by
  refine ⟨z.off,fun e => z.cheap e,?_⟩
  intro U _ _ e s k m
  rw [z.read s m]
  exact ⟨leaf_board ..,Finder.terminal s m v d p⟩
end Bud

theorem usable (d : Open P C x L X) (a : Branch P C h q M l φ x L) (s : Span C e)
    (m : e k = h) (p : Alt P.mat) (v : Honest P)
    (z : ∀ i, e (heads i).val = i.val) :
    (d.family a.low s z).slots.Total (X.contact x e) (X.probe x e k φ) := by
  have t := complete_source a s m z (shelf := d.family a.low s z) p v (d.sound a.low s z)
  rw [d.rows a.low s z] at t
  exact t

end Glue

end
end FastLDMI.TS2
