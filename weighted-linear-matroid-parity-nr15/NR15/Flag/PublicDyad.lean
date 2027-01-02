import NR15.Flag.Profile
import NR15.Flag.PublicGrow
import NR15.Flag.TinyStart

/-! The singleton case, also used for bottom children and for
unbranched roots. Both physical addresses are directly accessible. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)


def Dyad (M : Fold.Panel F) (x : Cabinet F) (s : Fin N → ℤ) (g : ℕ) (i : Fin N)
    (d : Ledger F N (Fin m)) :=
  ∃ (j : Fin N) (l : Fin m), Fold.Panel.peer M i.val = j.val ∧
    Fold.Panel.serial M i.val = l.val ∧ j ∈ Level.cell x g i ∧ j ≠ i ∧
    d = Ledger.initial F (wageOn N x g) s l j

theorem Dyad.single (v : Dyad M x s g i d) : d.n = 1 := by
  obtain ⟨j,l,_,_,_,_,rfl⟩ := v
  rfl

include r in
theorem Calendar.short [Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (safe : Safe Q T) (v : Slice x g R p h)
    (eq : ∀ i, y g i = Q (R.ofAxis i)) (live : k ∈ T)
    (m₀ : g ≤ Level.depth x (R.hub k).val)
    (b : ¬IndexStack.wide (R.hub k) (Level.cell x g (R.hub k))) :
    ∃ d : Ledger F N (Fin m), Dyad M x s g (R.hub k) d ∧ AtCell x y s g (R.hub k) d := by
  obtain ⟨j,q,w,n⟩ := r.peer (R.hub k)
  obtain ⟨l,e⟩ := c.data.real (R.hub k) (by rwa [R.own])
  have z := r.serial _ _ e
  obtain ⟨_,root⟩ := c.data.visible
  have h : R.ofAxis j = k := by
    have y : R.ofAxis j = R.ofAxis (R.hub k) :=
      (home_iff _ _ _).mp (root.covers j _ (congrArg τ.snd n.symm))
    exact y.trans (R.own _)
  have u := (v.agrees m₀).mpr h
  have a : Paired R k j := ⟨h,w,fun i h t => by_contra fun g =>
    b ⟨i,j,(v.agrees m₀).mpr h,u,t,w,g⟩⟩
  obtain ⟨o,t,_⟩ := Duplex.start c safe live a (n.symm.trans e)
  refine ⟨Ledger.initial F p s l j,⟨j,l,q,z,u,w,?_⟩,c.post r.sound.own r.sums v eq m₀ o t⟩
  have e : wageOn N x g j = p j := v.price u.1 r.sums r.sound.own
  simp only [Ledger.initial,e]

end NR15.Flag.Ordered


