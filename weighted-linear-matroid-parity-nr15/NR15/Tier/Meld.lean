import NR15.Root.Canonical

/-! From the actual stored child contacts and shear to the equality
output of a parent, keeping its precise original finite label. -/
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
  (z : Layer R p s h P)

def contact := exactForm (Drain.before R p h) (matrixForm z.K_alt)

def meld (k : H) : Channel F (Fin n) →ₗ[F] Channel F (Fin n) :=
  (focus (R.hub k)).comp ((Wedge.push z.L₀).toLinearMap.comp (contact z).C)

variable {z} {k : H} (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
include saved odd

theorem reduced_focus
    (bound : Exposure (Drain.before R p h) s w b x y)
    (even : b % 2 = 0) (m : P k w a x v) :
    focus (R.hub k) y = v := by
  have c := (saved k).real odd
  have focus_eq : focus (R.hub k) v = v := focused (saved.shape odd) m
  let r := Drain.before R p h
  let j := R.hub k
  have eq : ∀ i ∈ {i | R.ofAxis i = k}, p i = stretch r j ((h j).1:ℤ) i := by
    intro i e
    change R.ofAxis i = k at e
    simp only [r,j,Drain.before,Phys.adjust,Wedge.home,e,(saved k).size i e,stretch]
    split_ifs <;> omega
  have old := ((real_at c (saved k).place (saved k).held eq).bound m).1
  by_cases pos : 0 < ((h j).1:ℤ)
  · have u := (bound.stretch_part odd even j pos).forget_side.focus_unique old.forget_side j
    rwa [focus_fixed,show focus j v = v from focus_eq] at u
  have nt : ((h j).1:ℤ) = 0 := by omega
  rw [nt,show stretch r j 0 = r by ext i; simp [stretch]] at old
  exact (bound.forget_side.focus_unique old.forget_side _).trans focus_eq

theorem realized_meld {q : z.Tops → Tagged F (Fin n) L}
    (forgetful : (fun i => forget (q i)) = z.parts)
    (u : parts q z.boss k J w b x y) :
    Value (Recover.restore z.split q z.boss P) k J (meld z k y) := by
  have raw : grouped z.parts z.boss k w b x y := by
    rw [← forgetful]
    exact u.join
  obtain ⟨b',t,m⟩ := (z.backed k w (z.split.send x)).mpr ⟨x,⟨b,y,raw⟩,rfl⟩
  obtain ⟨e,g⟩ := Join.bound (V := virtuals z.hubs) (s := s) (p := Drain.before R p h) raw (fun i _ => (z.loaded.shape odd).real i)
  have a : Exposure (Drain.before R p h) s w b (z.split.send x)
      (Wedge.push z.L₀ ((contact z).C y)) :=
    (e.contract (B := contact z) z.K_legal.zero_slack).transport (f := z.L) (g := z.L₀) z.shear.priced
  have t' : meld z k y = t := by
    rw [meld,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
    exact reduced_focus (k := k) (w := w) (b := b) (a := b') (v := t) (x := z.split.send x) (y := Wedge.push z.L₀ ((contact z).C y)) saved odd a g m
  rw [t']
  exact ⟨w,b',z.split.send x,m,x,⟨b,y,u⟩,rfl⟩

end NR15.Tier.Tree
