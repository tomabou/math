import NR15.Tier.SvDual

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}


def Within (L : Set I) (p : P) := ∀ i : Dir I, coef p i ≠ 0 → i.1 ∈ L

structure Local (M : Endo) (L : Set I) : Prop where
  sits : ∀ p, Within L (M p)
  uses : ∀ p q : P, (∀ i : Dir I, i.1 ∈ L → coef p i = coef q i) → M p = M q

theorem Within.zero (L : Set I) : Within L (0:P) := fun i h => False.elim (h (coef_zero _))

theorem Within.add (e : Within L p) (g : Within L q) : Within L (p+q) := by
  intro i h
  by_contra k
  exact h (by rw [coef_add,not_ne_iff.mp (mt (e i) k),not_ne_iff.mp (mt (g i) k),zero_add])

theorem Within.more (e : Within L p) (g : L ⊆ J) : Within J p := fun i h => g (e i h)

theorem Within.letter (k : i.1 ∈ L) : Within L (Radius.letter F i) := by
  intro j h
  by_cases l : i = j
  · exact l ▸ k
  exact False.elim (h ((coef_letter ..).trans (if_neg l)))

theorem Within.act (e : Within L p) (u : OnAxes L x)
    (v : OnAxes J y) (d : Disjoint L J) :
    Spin.act p (x*y) = Spin.act p x * y := by
  have h : cut p.2 y = 0 := by
    rw [v.cut_eq (g:=0) (by
      intro i a
      exact not_ne_iff.mp (mt (e (i,false)) (Set.disjoint_left.mp d.symm a)))]
    simp
  rw [Spin.act,Spin.act,u.cut_product h,add_mul,mul_assoc]

theorem Local.multiply (m : Local M L) (g : Guard M x)
    (u : OnAxes L x) (v : OnAxes J y) (d : Disjoint L J) : Guard M (x*y) := by
  intro p f z
  let t := f.comp (LinearMap.mulRight F y)
  have h : M p = M (cov t x) := by
    apply m.uses
    intro i a
    have e := z (letter F (i.1,!i.2))
    have r := Within.act (Within.letter (F:=F) (i:=(i.1,!i.2)) a) u v d
    rw [pair_coef,r] at e
    rw [coef_cov,← show f (act (letter F (i.1,!i.2)) x * y) = t (act (letter F (i.1,!i.2)) x) from rfl]
    simpa only [Bool.not_not] using e
  rw [(m.sits _).act u v d,h,g.cov,zero_mul]

end NR15.Radius
