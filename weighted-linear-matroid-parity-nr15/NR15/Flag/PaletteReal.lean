import NR15.Flag.PaletteMatch

/-! Logical decoding of the color-preserving permutation. -/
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



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {u : Bundle.Packet} {w : Finset (Fin N)} {θ : d.Slot → Fin N}
  {σ : Mem ℕ} {J : Ids} 
  (v : AtCell x y s g i d)
  (e₀ : ∀ j, j ∈ w ↔ j ∈ Level.cell x g i)
  (size : d.n+1 = #w)
  (st : Bundle.Stores d u)
  (dye : ∀ j : Fin N, s j = TF.tone (decide (j.val < Level.count x)))
  (h₀ : Fold.Names J w)

open Palette
include v st e₀ size dye h₀

theorem AtCell.position :
    ∃ θ, Positioned x g i d (remap ((J,i.val,Level.count x),u)) θ := by
  let φ := remap ((J,i.val,Level.count x),u)
  have c := v.alignment e₀ size st dye h₀
  have m (l : Fin d.n) : l.val ∈ range (Bundle.count u) :=
    mem_range.mpr (l.isLt.trans_eq st.len.symm)
  have p (l : Fin d.n) : φ l.val ≠ i.val ∧ φ l.val ∈ w.image Fin.val :=
    mem_erase.mp (c.all.mapsTo (m l))
  choose ψ t q using fun l => mem_image.mp (p l).2
  have b (l : Fin d.n) : ψ l ≠ i := fun h =>
    (p l).1 ((q l).symm.trans (congrArg Fin.val h))
  refine ⟨extra i ψ,rfl,?_,?_,fun j => (q j).symm,?_⟩
  · rintro (_|l)
    · exact v.resident
    exact (e₀ _).mp (t l)
  · rintro (_|j) (_|k) h
    · rfl
    · exact (b k (Eq.symm h)).elim
    · exact (b j h).elim
    exact congrArg some (Fin.ext (c.all.injOn (m j) (m k)
      ((q j).symm.trans ((congrArg Fin.val h).trans (q k)))))
  intro j
  change d.tint j = TF.tone (decide ((ψ j).val < Level.count x))
  rw [st.color,q j,← hue h₀ (p j).2]
  exact congrArg _ (c.color _ (m j)).symm

omit v e₀ size h₀ in
theorem Profile.position (v : AtCell x y s (Fold.top a) (Fold.hub r.sound a) d)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0) :
    ∃ θ, Positioned x (Fold.top a) (Fold.hub r.sound a) d
      (remap ((Fold.body (Fold.Panel.lists M a.val),
        (Fold.hub r.sound a).val,Level.count x),u)) θ :=
  v.position (fun _ => Fold.in_body) (r.complete v calendar grows) st dye (r.more a).body

end NR15.Flag.Ordered
