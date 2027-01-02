import NR15.Flag.GateSingleStep
import NR15.Flag.GateTake

/-! Level-one or higher transfer of a live parent reading through one actual stored layer.
The child witness has precisely the restriction of the parent label
to the marked heavy child. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L] [Fintype L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {pay : L → ℤ} {own : z.Tops → Set L}


variable {S J : Type} [Fintype S] {small : S → C} {large : J → C}
  {heavy : z.Tops} {hit : Prop} {width : ℕ}
  {B : Finset L} {Y : Channel F (Fin N)}

theorem single_step
    [DecidableEq C] [Fintype C]
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Recover.Account q (z.boss ⁻¹' T) pay own)
    (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
    (cut : Heavy.Split o heavy small large)
    (inside : z.boss heavy = k) (a : z.hubs.ofAxis i = heavy)
    (b : i ≠ R.hub k) (c : i ≠ z.hubs.hub heavy)
    (marked : markedOn own B heavy)
    (pos : Position (o ∘ small) z.hubs.hub (v ∘ small) (trial z k)
      (z.hubs.hub heavy) (v ∘ large) (contact z))
    (enc : hit → pos.Valid width)
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B) :
    ∃ y : Leg q z.hubs.hub heavy (partID own B heavy),
      Advance width (marks {j | z.boss j = k} own B heavy).card hit
        (Leg.earlier pos.input y)
        (Leg.earlier (pos.initial.map z.L₀) x) := by
  let Y := x.value
  have live : response (coord F (R.hub k)) Y ≠ 0 := x.alive
  have present : Value (Recover.restore z.split q z.boss P) k B Y := x.valid
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j e
    change z.boss j ∈ T
    exact (show z.boss j = k from e).symm ▸ m
  have clear := mounted saved odd forgetful snd m old g cut inside a b c
  obtain ⟨_,_,_,t⟩ := present
  obtain ⟨_,_,_,H,u,e⟩ := (step saved odd forgetful snd m).back t
  obtain ⟨U,V,value,span,degree,h⟩ := factored g cut old acct sub u inside marked
  let x := response (coord F (z.hubs.hub heavy)) U
  let f := Heavy.update (contact z) (trial z k) (z.hubs.hub heavy) V
  have out : response (coord F (R.hub k)) Y = z.L₀ (f x) := by
    rw [e,h]
    exact read_eq z k _
  have alive : f x ≠ 0 := by
    intro z'
    apply live
    rw [out,z',map_zero]
  refine ⟨⟨U,value,?_⟩,pos.pass clear span degree ?_ (fun _ => alive) enc⟩
  · intro e
    exact alive ((congrArg f e).trans (map_zero f))
  intro m
  exact ⟨_,m,out.symm⟩

end NR15.Flag.Pf.Tag.Setting
