import NR15.Tier.MarketDesk

/-! Within each part, blanks stand for the physical pivot. This
makes the rows of the assembled local display independent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

open SignedTerminal

def column (x : Hand F) (s : Saved F) (y i : ℕ) :=
  if (slips s y).1.1 = 0 then (if axisAt x i = Deal.root x then (1:F) else 0)
  else query x s y (i+1)

def vector (x : Hand F) (s : Saved F) (y : ℕ) (i : Axis x) :=
  column x s y (number x i).val

section
variable {a : Cell F} {o : Output} {s : Saved F} (u : a.Result o s)
include u

theorem blank (y : Fin o.1) :
    (slips s y.val).1.1 = 0 ↔ a.localLabels o y = ∅ := by
  rw [u.records,ledger_card,card_eq_zero]

theorem at_blank (y : Fin o.1) (e : a.localLabels o y = ∅) (i : Axis a.x) :
    vector a.x s y.val i = if a.f i = a.j then 1 else 0 := by
  rw [vector,column,ite_eq_left ((blank u y).mpr e),a.site.address,a.site.root]
  simp only [Fin.val_inj]

theorem at_arm (y : Fin o.1) (e : a.localLabels o y ≠ ∅) :
    ∃ c : F, c ≠ 0 ∧ ∀ i, vector a.x s y.val i =
      c * response (coord F a.j) (a.raw (a.localLabels o y)) (a.f i) := by
  obtain ⟨c,t,h⟩ := u.arms y e
  refine ⟨c,t,fun i => ?_⟩
  rw [vector,column,ite_eq_right (mt (blank u y).mp e)]
  exact h i

theorem scale (y : Fin o.1) : ∃ c : F, c ≠ 0 ∧
    vector a.x s y.val = c • display F a.j a.f (a.raw (a.localLabels o y)) := by
  by_cases l : a.localLabels o y = ∅
  · refine ⟨1,one_ne_zero,?_⟩
    obtain ⟨j,m⟩ := a.screen.centre
    rw [one_smul,l,a.screen.blank,display_one j m]
    funext i
    rw [at_blank u y l i,← m]
    simp [axis,Pi.single_apply,a.f.injective.eq_iff]
  obtain ⟨c,t,h⟩ := at_arm u y l
  refine ⟨c,t,?_⟩
  funext i
  rw [h,Pi.smul_apply,smul_eq_mul]
  congr 1
  let V := a.localLabels o y
  change response (coord F a.j) (a.raw V) (a.f i) = Origin.read a.j (a.raw V) (Deal.pin a.j a.f i)
  by_cases e : a.f i = a.j
  · have b : response (coord F a.j) (a.raw V) (a.f i) = 0 :=
      not_ne_iff.mp fun h => (a.screen.free V _ h).1 e
    rw [b,Deal.pin,ite_eq_left e]
    change 0 = vac (a.raw V)
    rw [a.screen.pure V l,Tier.Tree.vac_spoke]
  rw [Deal.pin,ite_eq_right e]
  rfl

theorem independent : LinearIndependent F (fun y : Fin o.1 => vector a.x s y.val) := by
  obtain ⟨i,h⟩ := a.screen.centre
  let Z := fun y => display F a.j a.f (a.raw (a.localLabels o y))
  have t : LinearIndependent F Z := by
    apply LinearIndependent.of_comp (Deal.restore F a.j a.f i)
    have b : Deal.restore F a.j a.f i ∘ Z = a.raw ∘ a.localLabels o :=
      funext fun _ => a.screen.back i h _
    rw [b]
    exact u.tiers.independent
  choose c m e using scale u
  have b := t.units_smul (fun y => Units.mk0 (c y) (m y))
  have f : (fun y => vector a.x s (Fin.val (n:=o.1) y)) =
      (fun y => Units.mk0 (c y) (m y) • Z y) := funext e
  rw [f]
  exact b

end
end NR15.Tier.Market
