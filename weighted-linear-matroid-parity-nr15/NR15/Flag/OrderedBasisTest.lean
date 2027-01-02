import NR15.Flag.OrderedLegs

/-! On a true layer, every physical atlas coordinate is readable
by an ambient dual vector. Consequently its embedding is injective. -/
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
  (member : j ∈ stems z b.val) (diff : j ≠ R.hub k)
  {heavy : I → Prop}
  (heads : ∀ i, heavy (tip (big seed b i)))
  (prior : Priority ((contact z).table M) S (trial z k ∘ M) ρ w heavy)
  (normal : NR15.Root.Flag.Normal ((contact z).table M) S univ (trial z k ∘ M) ρ w)
local notation "J" => Pick seed b
local notation "LegsB" => Legs (contact z) (trial z k) (z.hubs.hub b.val)
  (lights seed b) z.hubs.hub (wings seed v b) (cores seed v b)
local notation "Z" => Index (Wedge.extend M) w
local notation "X" => cols (Wedge.extend M) w
local notation "R₁" => rank (Wedge.extend M) w
local notation "B₁" => position seed r b
local notation "E" => grove R k
local notation "G" => stems z b.val


include odd forgetful child a₀ in
theorem base_test (u : All seed) :
    test (Wedge.extend M) (coord F (z.hubs.hub (owner seed u))) =
      axis F (S (tip u)) := by
  rw [Atlas.read]
  funext x
  obtain ⟨j,rfl|rfl⟩ := a₀.full x
  · rw [Function.comp_apply,a₀.vector]
    have off : vector seed v j (z.hubs.hub (owner seed u)) = 0 := by
      by_cases t : owner seed u = owner seed j
      · rw [t]
        exact (deck child).free j
      exact childAt odd forgetful (deck child) j
        (fun e => t ((z.hubs.own _).symm.trans e))
    change vector seed v j (z.hubs.hub (owner seed u)) = _
    rw [off]
    simp [axis,a₀.diff j u]
  rw [Function.comp_apply,a₀.base]
  by_cases t : owner seed u = owner seed j
  · rw [t,(a₀.same _ _).mpr t]
    simp [coord,axis]
  have e : S (tip j) ≠ S (tip u) := fun x => t ((a₀.same _ _).mp x.symm)
  have g : z.hubs.hub (owner seed u) ≠ z.hubs.hub (owner seed j) :=
    fun x => t ((z.hubs.own _).symm.trans ((congrArg z.hubs.ofAxis x).trans (z.hubs.own _)))
  simp [coord,axis,e,g]

include odd forgetful child a₀ colored in
theorem atlas_test (x : I) :
    ∃ e, test (Wedge.extend M) e = axis F x := by
  obtain ⟨u,rfl|rfl⟩ := a₀.full x
  · obtain ⟨b,j⟩ := u
    have d := deck child
    have cut := Ordered.split seed b
    have c (x : All seed) : mono s (vector seed v x) :=
      colored x.1 _ x.2.prop
    have h := segment odd forgetful d cut b.prop c (big_indep child b)
    obtain ⟨l,u,_⟩ := h.coordinates (trial_priced z k) (contact_compatible z)
    exact ⟨_,foot a₀ u j⟩
  exact ⟨_,base_test odd forgetful child a₀ u⟩

include odd forgetful child a₀ colored in
theorem atlas_injective : Function.Injective (Wedge.extend (F:=F) M) := by
  intro x y e
  funext i
  obtain ⟨u,t⟩ := atlas_test odd forgetful child a₀ colored i
  rw [← axis_dot x i,← axis_dot y i,← t,pair,pair,e]

end TF
end NR15.Flag.Ordered

