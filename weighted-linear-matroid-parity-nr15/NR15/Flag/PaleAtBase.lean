import NR15.Flag.PaleTwins
import NR15.Flag.WarmLegs
import NR15.Flag.WarmWage
import NR15.Flag.PublicDyad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}


open NR15.Tier NR53.Packing Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}
  {p₀ : Level.Sound N x} {p₁ : Level.Sound M y}
  {a : Fold.Slot x} {a' : Fold.Slot y}
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift p₀ p₁ w σ a a')
  (legs : Legs x w σ P₀ P₁ code code')
  (shade : ∀ i, Aux.survives x w i → s' (σ i) = s i)



include g₀ a₀ t shade in
theorem Cloned.at_below
    (h : AtCell x Y s (Fold.bot a) (Fold.hub p₀ a) d)
    (h' : AtCell y Y' s' (Fold.bot a') (Fold.hub p₁ a') d')
    (match₀ : Cloned σ d d') (i : Fin d.n) (j : Fin d'.n) (e : i.val = j.val) :
    d'.tint j = d.tint i ∧ d'.price j = d.price i := by
  have nz : d.column i ≠ 0 :=
    (h.valid.pack.subindep (a:=some) (fun _ _ e => Option.some.inj e)
      (fun _ => by simp)).ne_zero i
  obtain ⟨k,l⟩ := Function.ne_iff.mp nz
  have c : k ∈ Fold.Core p₀ a := Fold.in_core.mpr (h.zone i k l)
  have w : d'.column j (σ k) ≠ 0 := by
    rw [match₀.atIdx i j e, send_at (t.inj p₀ p₁ g₀ a₀) (Z:=↑(Fold.Body p₀ a))
      (zone_iff.mpr (fun t u => Fold.shrink p₀ a (Fold.in_core.mpr (h.zone i t u)))) (Fold.shrink p₀ a c)]
    exact l
  refine ⟨(h'.valid.hues j _ w).symm.trans
    ((shade k (t.survives p₀ p₁ g₀ a₀ (Fold.shrink p₀ a c))).trans (h.valid.hues i _ l)),?_⟩
  exact (h'.valid.prices j _ w).symm.trans
    ((t.bottom_wage p₀ p₁ g₀ a₀ c).symm.trans (h.valid.prices i _ l))

end NR15.Flag.Aux
