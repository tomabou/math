import NR15.Tier.Best

/-! Neutrality is excluded by the actual vacuum on the branch.
The trial and its auxiliary partner play no part in this argument. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Module Builder Finset Matrix
variable {F I C H L W : Type} [Field F] [DecidableEq I]

theorem Step.cleared [DecidableEq L] [DecidableEq C]
    {o : C → H} {stem : H → I} {v : C → I → F}
    {A : Form F (I → F)} {label : C → Finset L} {w : C → ℤ}
    {Q : H → Tagged F I L} {T : Set H} {P : Tagged F I L}
    {M : Channel F I →ₗ[F] Channel F I} {j : I}
    (step : Step Q T P M j) (emit : Emits Q T o (letter o stem v) w label)
    (filled : ∀ i, label i ≠ ∅)
    (vacuum : ∀ y, vac (M y) = vac (A.C y)) :
    Heavy.cleared A o stem v := by
  intro i ne
  have n : members label i ≠ ∅ := by
    intro e
    apply ne
    apply Subtype.ext
    apply Finset.eq_empty_of_forall_notMem
    intro j m
    obtain ⟨l,b⟩ := Finset.nonempty_iff_ne_empty.mpr (filled j)
    have v : l ∈ members label i := mem_biUnion.mpr ⟨j,m,b⟩
    rw [e] at v
    exact notMem_empty _ v
  obtain ⟨t,z,a,b,x,h⟩ := step.actual emit i
  rw [map_smul] at h
  have c := congrArg vac (step.pure h n)
  rw [vac_spoke,map_smul,vacuum,smul_eq_mul] at c
  exact (mul_eq_zero.mp c.symm).resolve_left z

omit [DecidableEq I] in
theorem preimageList {f : C → H} {L : List H}
    (inj : Function.Injective f) (nodup : L.Nodup)
    (range : ∀ i, i ∈ L ↔ i ∈ Set.range f) :
    ∃ l : List C, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.map f = L := by
  choose g eq using fun i : {i // i ∈ L} => (range i.val).mp i.property
  have full : (L.attach.map g).map f = L := by
    rw [List.map_map,show f ∘ g = Subtype.val from funext eq]
    simp
  refine ⟨_,List.Nodup.of_map f (full.symm ▸ nodup),?_,full⟩
  intro i
  have h : f i ∈ (L.attach.map g).map f := by
    rw [full]; exact (range _).mpr ⟨i,rfl⟩
  obtain ⟨j,m,e⟩ := List.mem_map.mp h
  exact inj e ▸ m

omit [DecidableEq I] in
theorem word_map (F : Type) [Field F] (w : W → I → F) (f : C → W)
    (l : List C) : Wedge.word F w (l.map f) = Wedge.word F (w ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,Wedge.word,Wedge.word,ih]; rfl

theorem Coordinates.noNeutral [Fintype W] [DecidableEq W]
    {x : Builder.Input F}
    {o : Fin (count x) → H} {leg : Y x → B x ⊕ W}
    {K : Matrix (B x) W F} {f : B x ⊕ W → F}
    {A : Form F (I → F)} {d : Dual F (I → F)}
    {stem : H → I} {v : Fin (count x) → I → F}
    {w : B x ⊕ W → I → F}
    (c : Coordinates A d o stem v leg w K f)
    (safe : Heavy.cleared A o stem v) :
    NoNeutral K leg := by
  classical
  intro T _ inj ne r
  have g := (compatible_iff T).mpr inj
  let t : Choice o := ⟨picks T,(c.iff _).mp g⟩
  have n : t ≠ choices o := by
    obtain ⟨⟨i,b⟩⟩ := ne
    intro e
    have m : i.val ∈ t.val := (mem_picks _ _).mpr i.property
    rw [e] at m
    exact notMem_empty _ m
  have p := safe t n
  unfold product at p
  rw [← c.word_eq,term,push_word,show extend w ∘ axis F = w from funext (extend_axis w)] at p
  have nd := g.nodup (nodup_toList (picks T)) (fun _ => mem_toList.mp)
  obtain ⟨l,u,h,eq⟩ := preimageList inj nd (fun i => by
    rw [← names_eq,mem_axesList];simp [Builder.names])
  change vac (A.C (Wedge.word F w (axesList leg (picks T).toList))) = 0 at p
  rw [← eq,word_map] at p
  apply ((A.paired (w ∘ leg ∘ indexLeg T) u h).mpr ?_) p
  rw [← c.form] at r
  exact r

end NR15.Tier.Tree
