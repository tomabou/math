import NR15.Flag.OrderedArea
import NR15.Flag.GateVisible
import NR15.Root.SingleFlag

/-! The saturation needed by TF is a consequence of the actual
stored star realization. A missing test would define a linear form on
the entire part vanishing on every off-pivot axis. -/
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

local notation "Resp" => responseOn (o:=owner seed) (contact z) (trial z k)
  (letter (owner seed) z.hubs.hub (vector seed v))
local notation "RespSpace" => span F (Set.range (z.L₀ ∘ Resp))

include saved odd forgetful snd m old child in
theorem off_axis (a : R.ofAxis i = k) (b : i ≠ R.hub k) :
    axis F i ∈ RespSpace := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j e
    change z.boss j ∈ T
    exact (show z.boss j = k from e).symm ▸ m
  have eq : (fun i => forget (Recover.restore z.split q z.boss P i)) = P := by
    apply forget_restore
    rw [forgetful]
    exact z.backed
  have c : span F (tightSet (P k)) ≤ (RespSpace).comap (response (coord F (R.hub k))) := by
    apply span_le.mpr
    rintro y ⟨w,d,x,l⟩
    have tag : forget (Recover.restore z.split q z.boss P k) w d x y := by
      rw [show forget (Recover.restore z.split q z.boss P k) = P k from congrFun eq k]
      exact l
    obtain ⟨_,t⟩ := tag
    have r := (step saved odd forgetful snd m).covered ((deck child).cover old sub) t
    rw [family_eq] at r
    change response (coord F (R.hub k)) y ∈ RespSpace
    exact (Tier.above_le (fun i _ => subset_span (Set.mem_range_self i))) r
  rw [(realizes (saved.shape odd) k).span] at c
  have t := c (subset_span (show basisElt F i * basisElt F (R.hub k) ∈
      Wedge.stars F (R.hub k) {i | R.ofAxis i = k} from
      Or.inr ⟨i,a,b,rfl⟩))
  rw [Submodule.mem_comap,basisElt,basisElt,response_pair] at t
  simpa [coord,axis,b,Ne.symm b] using t

include saved odd forgetful snd m old child a₀ colored in
theorem filled : NR15.Root.Flag.Filled K₀ S univ (f₀ ∘ M) := by
  intro g fail x e
  have a := atlas_injective odd forgetful child a₀ colored
  obtain ⟨C,t⟩ := (J₀).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((shear_injective z).comp a))
  let d : Dual F (Fin N → F) := ((dotProductEquiv F I) g).comp C
  have dg (x : I → F) : d (J₀ x) = g ⬝ᵥ x := by
    change (dotProductEquiv F I) g ((C.comp J₀) x) = _
    rw [t,LinearMap.id_apply,dotProductEquiv_apply_apply]
  let u := d.comp z.L₀
  have tg : test L₀ u = g := by
    funext i
    rw [← dot_axis (test L₀ u) i,← dot_axis g i,pair]
    exact dg _
  have c : RespSpace ≤ LinearMap.ker d := by
    apply span_le.mpr
    rintro _ ⟨b,rfl⟩
    change u (Resp b) = 0
    by_contra y
    have w := stars saved odd forgetful snd m child a₀
    have v := (a₀.wins w b (x:=u) (d:=f₀)).mpr y
    rw [tg,NR15.Root.Flag.won_iff w] at v
    exact fail _ v.1 v.2
  have place : J₀ x ∈ zone F E := by
    apply shear_in z
    rw [← atlas_range odd forgetful child a₀]
    exact ⟨_,rfl⟩
  have zero : J₀ x (R.hub k) = 0 := by
    have y := e.2
    rw [← Atlas.read M (trial z k),pair] at y
    exact y
  have loc : J₀ x ∈ zone F (E \ {R.hub k}) :=
    zone_iff.mpr fun i h => ⟨zone_iff.mp place _ h,fun q =>
      h ((congrArg (J₀ x) (show i = R.hub k from q)).trans zero)⟩
  rw [← dg]
  exact c (zone_le (fun _ d => off_axis saved odd forgetful snd m old child d.1 d.2) loc)

include saved odd forgetful snd m old child a₀ colored in
theorem saturation : NR15.Root.Flag.Saturated K₀ S (f₀ ∘ M) := by
  obtain ⟨_,t⟩ := marker odd forgetful child a₀
  exact NR15.Root.Flag.saturated (filled saved odd forgetful snd m old child a₀ colored) t

end TF
end NR15.Flag.Ordered
