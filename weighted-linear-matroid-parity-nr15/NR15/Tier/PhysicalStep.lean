import NR15.Tier.Step

/-! The conditions of one branch hold for the actual stored frame.
No oracle for equality witnesses is used. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags
variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {L : Type} [DecidableEq L]
  {J : Finset L} {w b a : ℤ} {x y v : Channel F (Fin n)}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin n) L}
  {k : H} {T : Set H}
  (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
include saved odd forgetful

theorem match_meld
    (u : parts q z.boss k J w b x y) (m : P k w a (z.split.send x) v) :
    meld z k y = v := by
  have raw : grouped z.parts z.boss k w b x y := by
    rw [← forgetful]
    exact u.join
  obtain ⟨e,g⟩ := Join.bound (V := virtuals z.hubs) (s := s)
    (p := Drain.before R p h) raw (fun i _ => (z.loaded.shape odd).real i)
  have bound : Exposure (Drain.before R p h) s w b (z.split.send x)
      (Wedge.push z.L₀ ((contact z).C y)) :=
    (e.contract (B := contact z) z.K_legal.zero_slack).transport (f := z.L) (g := z.L₀)
      z.shear.priced
  rw [meld,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  exact reduced_focus (k := k) (w := w) (b := b) (a := a) (v := v) (x := z.split.send x)
    (y := Wedge.push z.L₀ ((contact z).C y)) saved odd bound g m

theorem step (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T) :
    Step q {i | z.boss i = k} (Recover.restore z.split q z.boss P k)
      (meld z k) (R.hub k) := by
  constructor
  · intro w b x y q'
    exact snd.blank k m _ ⟨w,b,x,q'⟩
  · intro J w b x y q' ne
    have e : Value (Recover.restore z.split q z.boss P) k J y := ⟨w,b,x,q'⟩
    exact spoke_eq _ (snd.fixed k m _ _ e) (snd.safe _ m _ ne _ e)
  · intro J w b x y t
    exact realized_meld (z := z) (k := k) saved odd forgetful (J := J) (w := w)
      (b := b) (x := x) (y := y) t
  · rintro J a d _ v ⟨e,x,⟨b,y,u⟩,rfl⟩
    exact ⟨a,b,x,y,u,(match_meld (z := z) (k := k) (w := a) (a := d)
      (v := v) saved odd forgetful u e).symm⟩

end NR15.Tier.Tree
