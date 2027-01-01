import WLMI.NumberHeight.Costs
import WLMI.Circuits.GenLoop
import WLMI.ColorHeight.Miss

/-! # Bounded real factors in slot expressions -/
noncomputable section
namespace WLMI.Design
open ColorHeight Weave Filter
open scoped Classical
variable {C D : Scope} {X Y : Ty} {n : C.Aux}
  {f g : ∀ p, C.D p → ℝ}

def Small (C : Scope) (f : ∀ p, C.D p → ℝ) : Prop :=
  ∃ e : Expr C.A .real, Moderate e ∧ ∀ᶠ p in stages, ∀ x, e.on p (C.val p x) = f p x

theorem Small.gen (h : Small C f) : RlG C f := by
  obtain ⟨a,ca,ha⟩ := h
  exact ⟨a,ca.checked,ha⟩

theorem Small.change (h : Small C f) (e : ∀ p x, f p x = g p x) : Small C g := by
  obtain ⟨a,ca,ha⟩ := h
  exact ⟨a,ca,ha.mono fun p hp x => (hp x).trans (e p x)⟩

theorem Small.pull (hf : Small C f) (j : ∀ p, D.D p → C.D p)
    (hj : Gen D C.A (fun p x => C.val p (j p x))) :
    Small D (fun p x => f p (j p x)) := by
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨b,cb,hb⟩ := hj
  refine ⟨.seq b a,ca.pull cb,?_⟩
  filter_upwards [ha,hb] with p ha hb
  intro x
  rw [← ha]
  change a.on p (b.on p (D.val p x)) = _
  rw [hb]

theorem Small.next {g : (C.each n).Data .real} (h : Small (C.each n) g) (f : C.Trace Y) :
    Small (C.walk n Y f) g :=
  h.pull (D:=C.walk n Y f) (fun _ x => x)
    ((Gen.here (C.walk n Y f)).fst.pair (Gen.here (C.walk n Y f)).snd.fst)

theorem Small.zero : Small C (fun _ _ => 0) :=
  ⟨.atom .origin,.zero,Eventually.of_forall fun _ _ => rfl⟩

theorem Small.one : Small C (fun _ _ => 1) :=
  ⟨.atom .unit,.one,Eventually.of_forall fun _ _ => rfl⟩

theorem Small.inv (h : Small C f) : Small C (fun p i => (f p i)⁻¹) := by
  obtain ⟨a,ca,ha⟩ := h
  refine ⟨.seq a (.atom .recip),ca.inv,?_⟩
  filter_upwards [ha] with p ha
  intro i; rw [← ha]; rfl

theorem Small.ite {P : ∀ p, C.D p → Prop} [∀ p, DecidablePred (P p)]
    (hp : Test C P) (hf : Small C f) (hg : Small C g) :
    Small C (fun p i => if P p i then f p i else g p i) := by
  obtain ⟨c,cc,hc⟩ := hp
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨b,cb,hb⟩ := hg
  refine ⟨.ite c a b,.ite cc ca cb,?_⟩
  filter_upwards [hc,ha,hb] with p hc ha hb
  intro i
  change (if (c.on p (C.val p i):Bool) then a.on p (C.val p i) else b.on p (C.val p i)) = _
  simp only [hc,ha,hb,decide_eq_true_eq]

theorem RlG.mul (hf : RlG C f) (hg : Small C g) :
    RlG C (fun p x => f p x * g p x) := by
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨b,cb,hb⟩ := hg
  refine ⟨.seq (.pair a b) (.atom .times),ca.mul cb,?_⟩
  filter_upwards [ha,hb] with p ha hb
  intro i; rw [← ha,← hb]; rfl

theorem NatG.asSmall (ha : NatG C n) (hfit : Fits C n) :
    Small C (fun p x => n p x) := by
  obtain ⟨a,ca,ha⟩ := ha
  refine ⟨tally a,.tally ca,?_⟩
  filter_upwards [ha,hfit] with p ha hfit
  intro i; rw [tally_on,ha,min_eq_right (hfit i)]

theorem Small.miss {c : ℕ → ℕ} (hc : Expo c) :
    Small C (fun p _ => Spectrum.miss (c p.t)) := by
  obtain ⟨a,ca,ha⟩ := NatG.slot (C:=C) hc
  refine ⟨missExpr a,.miss ca,?_⟩
  filter_upwards [ha,space hc] with p ha hs
  intro i; rw [miss_on,ha,min_eq_right hs.le]

end WLMI.Design
