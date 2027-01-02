import NR15.Root.HighSpacing
import NR15.Root.HighBoost
import NR15.Root.HighEffects

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


variable {K U' H' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' H'}
  {α : Halo (Fin n) K} {T : ℕ} {y : Cabinet F}

structure Bright (a : Halo (Fin n) K) (y : Cabinet F) : Prop where
  cluster : ∀ i j, currentPin n y i = currentPin n y j →
    a.color (leftTime y) i = a.color (leftTime y) j
  tariff : ∀ i j, entries n y i j ≠ 0 →
    a.toll (leftTime y) i j ≤ evalAt n y.1.1.1.2 i + evalAt n y.1.1.1.2 j
  base : ∀ i : Fin n, y.1.1.1.1.2.2.2 i.val ≠ 0 → leftTime y ≤ a.level i

theorem Bright.sound (b : Bright α y) (v : InputOK R y.1.1.1.1) :
    α.Sound (leftTime y) R D.B D.c (evalAt n y.1.1.1.2) := by
  constructor
  · intro i j e;exact b.cluster _ _ (by rw [(printed v).1];exact congrArg R.hub e)
  · intro i j e;exact b.tariff _ _ (by rwa [(printed v).2])
  intro i e;exact b.base i (by rwa [v.input])

theorem bright (v : InputOK R y.1.1.1.1)
    (b : α.Sound (leftTime y) R D.B D.c (evalAt n y.1.1.1.2)) : Bright α y := by
  constructor
  · intro i j e;rw [(printed v).1] at e
    exact b.cluster _ _ ((home_iff ..).mp e)
  · intro i j e;exact b.tariff _ _ (by rwa [←(printed v).2])
  intro i e;exact b.tip i (by rwa [←v.input])

def intensity (R : Hubs D H) (f : Fin n → Prop) (a : Halo (Fin n) K) (T : ℕ)
    (i : Fin n) := if f (Wedge.home R i) then T else a.level i

structure Dim (α : Halo (Fin n) K) (R : Hubs D H) (q : Fin n → ℤ) (M : ℕ) : Prop where
  ceiling : ∀ i, α.level i ≤ 2*M
  matchD : ∀ i j, R.ofAxis i = R.ofAxis j → α.d.val i j = 0
  level : ∀ i j, R.ofAxis i = R.ofAxis j → α.level i = α.level j
  matchTag : ∀ i j, R.ofAxis i = R.ofAxis j → 0 < α.level i → α.site i = α.site j
  pay : ∀ i j, D.B i j ≠ 0 → α.toll (2*M) i j ≤ q i + q j

variable {q : Fin n → ℤ} {M : ℕ}

def Dim.boost (e : Dim α R q M) (f : Fin n → Prop) :=
  α.boost R.ofAxis e.matchD (intensity R f α (2*M))

theorem Dim.cluster (e : Dim α R q M) (i j : Fin n) (u : R.ofAxis i = R.ofAxis j) :
    (e.boost f).color T i = (e.boost f).color T j := by
  apply Halo.boost_eq e.matchD u (e.level i j u) (e.matchTag i j u)
  have h : Wedge.home R i = Wedge.home R j := congrArg R.hub u
  unfold intensity;rw [h,e.level _ _ u]

theorem Dim.higher (e : Dim α R q M) (i : Fin n) : α.level i ≤ intensity R f α (2*M) i := by
  unfold intensity;split;exact e.ceiling i;exact le_rfl

end Glow
end NR15.Root.High
