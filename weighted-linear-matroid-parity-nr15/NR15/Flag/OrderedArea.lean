import NR15.Flag.OrderedBasisTest

/-! The actual star coordinates span the entire part. Each child has
at least one arm, including at a reversed ordinary real leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}

open Pf.Tag.Setting NR15.Root
namespace TF

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F] [Fintype L]
  {Y : ↥(Children z k) → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {S : I → I} {seed : ∀ i,Y i} {tip : All seed → I} {M : I → Fin N → F}
  {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
  {groups : ∀ i,Y i → Finset L} {r : ∀ i,Y i → ℕ} {v : ∀ i,Y i → Fin N → F}
  {pay : L → ℤ} {own : z.Tops → Set L}
  (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
  (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
  (acct : Account q (z.boss ⁻¹' T) pay own)
  (child : ∀ i, Box (q i.val) (z.hubs.hub i.val) (seed i) (v i) (groups i) (r i))
  (a₀ : Atlas (owner seed) S tip z.hubs.hub (vector seed v) M)
  (paid : ∀ i, ρ (tip i) = priority seed r i)

variable {b : ↥(Children z k)} {j : Fin N}
  (colored : ∀ i a, a ≠ seed i → mono s (v i a))

open Submodule
local notation "E" => grove R k
local notation "f₀" => trial z k
local notation "L₀" => Wedge.extend (F:=F) M
local notation "J₀" => z.L₀.comp (Wedge.extend (F:=F) M)
local notation "K₀" => Wedge.Form.table (contact z) M

theorem zone_le {B : Set (Fin N)} {W : Submodule F (Fin N → F)}
    (a : ∀ i ∈ B, axis F i ∈ W) : zone F B ≤ W := by
  intro x e
  have w : x = ∑ i, x i • axis F i := by
    ext i
    exact (embed_at (f:=id) Function.injective_id x i).symm
  rw [w]
  apply sum_mem
  intro i _
  by_cases n : x i = 0
  · rw [n,zero_smul]
    exact zero_mem _
  exact W.smul_mem _ (a _ (zone_iff.mp e _ n))

theorem shear_in (z : Layer R p s h P) :
    zone F E ≤ (zone F E).comap z.L₀ := by
  apply zone_le
  intro i n
  rw [Submodule.mem_comap,Peel.L₀,offset_axis]
  exact add_mem (atom n)
    ((zone F E).smul_mem _ (atom ((R.own _).trans (show R.ofAxis i = k from n))))

include odd forgetful child in
theorem has_arm (b : ↥(Children z k)) : Nonempty (Pick seed b) := by
  obtain ⟨t,m⟩ := z.hubs.exists_tip b.val
  have e : z.hubs.tip t ∈ stems z b.val :=
    ⟨m,by rw [← m]; exact z.hubs.diff t⟩
  have y := loaded odd forgetful (deck child) (Ordered.split seed b) b.prop _ e
  by_contra h
  have z₀ : span F (Set.range (vector seed v ∘ big seed b)) ≤ ⊥ := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (h ⟨i⟩).elim
  have q : axis F (z.hubs.tip t) = 0 := z₀ y
  have u := congrFun q (z.hubs.tip t)
  simp [axis] at u

include odd forgetful child a₀ in
theorem atlas_range : LinearMap.range L₀ = zone F E := by
  have g := deck child
  have e (u : All seed) : M (tip u) ∈ LinearMap.range L₀ :=
    ⟨axis F (tip u),extend_axis _ _⟩
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    have loc (i : I) : M i ∈ zone F E := by
      obtain ⟨u,rfl|rfl⟩ := a₀.full i
      · rw [a₀.vector,zone_iff]
        intro j p
        have q : z.hubs.ofAxis j = owner seed u :=
          by_contradiction fun n => p (childAt odd forgetful g u n)
        exact (z.belongs j).symm.trans ((congrArg z.boss q).trans (g.inside u))
      rw [a₀.base]
      exact atom ((z.belongs _).symm.trans ((congrArg z.boss (z.hubs.own _)).trans (g.inside u)))
    have w : y = ∑ i, y i • axis F i := by
      ext i
      exact (embed_at (f:=id) Function.injective_id y i).symm
    rw [w,map_sum]
    apply sum_mem
    intro i _
    rw [map_smul,extend_axis]
    exact (zone F E).smul_mem _ (loc _)
  apply zone_le
  intro i m₀
  let b : ↥(Children z k) := ⟨z.hubs.ofAxis i,(z.belongs _).trans m₀⟩
  by_cases n : i = z.hubs.hub b.val
  · obtain ⟨u⟩ := has_arm odd forgetful child b
    exact ⟨axis F (S (tip (big seed b u))),by rw [extend_axis,a₀.base]; exact congrArg (axis F) n.symm⟩
  have y := loaded odd forgetful g (Ordered.split seed b) b.prop i ⟨rfl,n⟩
  refine (show span F (Set.range (vector seed v ∘ big seed b)) ≤ LinearMap.range L₀ from ?_) y
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [Function.comp_apply,← a₀.vector]
  exact e _

include odd forgetful child a₀ in
theorem marker : ∃ y, NR15.Root.Flag.End univ (f₀ ∘ M) y := by
  have t : axis F (R.hub k) ∈ LinearMap.range L₀ := by
    rw [atlas_range odd forgetful child a₀]
    exact atom (R.own _)
  obtain ⟨y,g⟩ := t
  exact ⟨y,fun i e => (e (mem_univ i)).elim,by rw [← Atlas.read M (trial z k),pair,g,trial_hub]⟩

end TF
end NR15.Flag.Ordered
