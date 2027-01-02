import NR15.Tier.FoldPanel
import NR15.Flag.RawProbes

/-! Variant for global calendars that also contain dummy pairs.
No serial number is required for a dummy. -/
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


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open NR15.Tier NR15.Tier.Fold

variable [DecidableEq F] {m : ℕ} {w : Fold.Panel F}

open Fold.Panel
structure Profile (z : Fold.Panel F) (x : Cabinet F) (τ : Reprice.Task K N) (f : Fin m → K) : Prop where
  same : Panel.cabinet z = Uncut.thin x
  sound : Level.Sound N x
  sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val)
  full : Fold.Full N x (contacts z)
  valid : Fold.Valid sound (directory z)
  more : More sound (lists z)
  packed : Packed sound (order z)
  peer : ∀ i : Fin N, ∃ j : Fin N, Panel.peer z i.val = j.val ∧ j ≠ i ∧ τ.name i = τ.name j

  serial : ∀ (i : Fin N) (j : Fin m), τ.name i = f j → Panel.serial z i.val = j.val

theorem Profile.ofReady {f : Fin m → K} (r : Fold.Panel.Ready w x τ f)
    (u : Function.Injective f) : Profile w x τ f := by
  refine ⟨r.same,r.sound,r.sums,r.full,r.valid,r.more,r.packed,r.peer,?_⟩
  intro i j h
  obtain ⟨l,e,b⟩ := r.serial i
  exact b.trans (congrArg Fin.val (u (e.symm.trans h)))

theorem Profile.known {f : Fin m → K} (r : Profile w x τ f) : Probe.Known w.1 x N :=
  ⟨r.same,r.full,r.sums,r.sound.own⟩

end NR15.Flag.Ordered

