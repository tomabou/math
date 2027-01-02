import NR15.Flag.PalettePositions

/-! Assign one physical name of the same color to each arm. -/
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

theorem AtCell.alignment :
    Coupled (range (Bundle.count u)) ((w.image Fin.val).erase i.val)
      (Bundle.black u) (flagged J (Level.count x))
      (remap ((J,i.val,Level.count x),u)) := by
  obtain ⟨a,h⟩ := v.valid.matching
  have l (j) : a j ∈ w := (e₀ _).mpr (v.spots h _)
  let φ (j : ℕ) := if t : j < d.n then (a (some ⟨j,t⟩)).val else 0
  have e (j : Fin d.n) : φ j.val = (a (some j)).val := dif_pos j.isLt
  have b (j : ℕ) (m : j ∈ range (Bundle.count u)) : j < d.n :=
    (mem_range.mp m).trans_eq st.len
  refine remapped (r:=((J,i.val,Level.count x),u)) (f:=φ) h₀ ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j m
    change φ j ∈ (w.image Fin.val).erase i.val
    rw [e ⟨j,b j m⟩]
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (l _)⟩
    exact fun z => Option.some_ne_none _ (h.inj ((Fin.ext z).trans h.pivot.symm))
  · intro j p k q t
    rw [e ⟨j,b j p⟩,e ⟨k,b k q⟩] at t
    exact congrArg Fin.val (Option.some.inj (h.inj (Fin.ext t)))
  · intro j t
    obtain ⟨m,l'⟩ := mem_erase.mp t
    obtain ⟨k,p,rfl⟩ := mem_image.mp l'
    obtain ⟨_|j,rfl⟩ := exact_space l h.inj size p
    · exact (m (congrArg Fin.val h.pivot)).elim
    exact ⟨_,mem_range.mpr (j.isLt.trans_eq st.len.symm),e j⟩
  intro j m
  let s : Fin d.n := ⟨j,b j m⟩
  change flagged J (Level.count x) (φ j) = Bundle.black u j
  rw [e s,hue h₀ (mem_image_of_mem _ (l _))]
  exact tone_inj ((dye _).symm.trans ((v.valid.hues _ _ (h.nonzero s)).trans (st.color _)))

end NR15.Flag.Ordered
