import NR15.Tier.Solution

/-! One uncompressed merge, from the actual odd result to a book
on the actual restored finite labels and physical directions. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags Builder
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H}
  {x : Builder.Input F} {W : Type} [Fintype W] [DecidableEq W]
  {o : Fin (count x) → z.Tops} {leg : Y x → B x ⊕ W}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {v : Fin (count x) → Fin N → F}
  {w : B x ⊕ W → Fin N → F} {addr : B x ⊕ W → ℕ}
  {a : Mem ℕ} {n : ℕ} {l : Mem Ids}
  {labels : Fin (count x) → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

omit [DecidableEq F] in
theorem family_eq {C : Type} (z : Layer R p s h P) (k : H)
    (o : C → z.Tops) (u : C → Channel F (Fin N)) :
    family (meld z k) (R.hub k) o u =
      z.L₀ ∘ responseOn (o := o) (contact z) (trial z k) u := by
  funext i
  exact read_eq z _ _

theorem direct
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (acct : Recover.Account q (z.boss ⁻¹' T) pay own)
    (g : Children q {i | z.boss i = k} o z.hubs.hub v labels)
    (c : Coordinates (contact z) (trial z k) o z.hubs.hub v leg w K f)
    (sln : Solution K f leg addr a n l)
    (price : ∀ i, scores x i.val = labelCost labels i)
    (inj : Function.Injective (extend (F := F) w))
    (mono : Ordinary.MonoTrial (white x) f) :
    Book (Recover.restore z.split q z.boss P k) (R.hub k)
      (fun i : Realized x a n l => z.L₀ (directions w addr i))
      (members labels ∘ c.selectedAt sln) := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro i h
    change z.boss i ∈ T
    exact (show z.boss i = k from h).symm ▸ m
  apply (step saved odd forgetful snd m).book (g.covers old sub) (g.emits acct sub)
  · rw [family_eq]
    exact (c.tiers price inj mono sln.honest).push z.L₀ (shear_injective z)
  · intro i
    obtain ⟨t,u,e⟩ := c.expanded sln mono i
    exact ⟨t,u,by rw [family_eq,e,map_smul];rfl⟩

end NR15.Tier.Tree
