import NR15.Root.HollowRows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

theorem Pile.rebuild (p : Pile K Q u v H) (r : Nonsingular K Q) (j : J) :
    v j = mix (fun i => key K Q (u i)) (Hᵀ j) := by
  have q := (p.supported j).sub (mix_on (fun i => key_on K Q (u i)) (Hᵀ j))
  apply sub_eq_zero.mp
  have m := rad_of_link q (K:=K) (fun y t => by
    rw [link,mulVec_sub,dotProduct_sub,← link,p.entry _ t,← link,mixed_right p.alt]
    apply sub_eq_zero.mpr
    change Hᵀ j ⬝ᵥ (mark u y) = _
    congr 1
    ext i
    rw [link,dot_on t (key_eq r _),mark,dotProduct_comm])
  exact r _ m.1 m.2

theorem Pile.nonzero (p : Pile K Q u v H) (r : Nonsingular K Q)
    (e : ∀ j, On (E j) (v j)) (n : ∀ j, v j ≠ 0) (j : J) :
    ∃ i, trim (E j) (key K Q (u i)) ≠ 0 := by
  obtain ⟨k,z⟩ := chunk_nonzero _ n j
  have m : k ∈ E j := by_contra fun q => z (e j _ q)
  by_contra! q
  apply z
  rw [p.rebuild r j]
  apply sum_eq_zero
  intro i _
  have y := congrFun (q i) k
  rw [trim_in m] at y
  dsimp only
  rw [y,Pi.zero_apply,mul_zero]

theorem mix_trim (e : ∀ j, On (E j) (v j))
    (a : Pairwise (fun i j => Disjoint (E i) (E j))) (j : J) (d : J → F) :
    trim (E j) (mix v d) = d j • v j := by
  classical
  ext i
  by_cases m : i ∈ E j
  · rw [trim_in m]
    change (∑ l, d l * v l i) = d j * v j i
    rw [sum_eq_single_of_mem j (mem_univ _)]
    exact fun l _ t => by rw [e _ _ (fun z => disjoint_left.mp (a t) z m),mul_zero]
  rw [trim_on _ _ _ m,Pi.smul_apply,e _ _ m,smul_zero]

theorem Screen.signal (c : Screen K Q B S E s u v H) (j : J) :
    (∃ i, trim (E j) (key K Q (u i)) ≠ 0) ∧
    ∀ i, trim (E j) (key K Q (u i)) ≠ 0 →
      ∃ b : F, b ≠ 0 ∧ trim (E j) (key K Q (u i)) = b • v j := by
  have r := c.step.elim.regular
  have e := fun j => (c.ray j).rad.1
  refine ⟨c.model.nonzero r e (fun j => (c.ray j).ne) j,fun i n => ?_⟩
  obtain ⟨d,o⟩ := c.model.key_mixed c.reg r i
  have g := (congrArg (trim (E j)) o).trans (mix_trim e c.rooms.apart j d)
  exact ⟨_,fun z => n (by rw [g,z,zero_smul]),g⟩

end NR15.Root.Hollow
