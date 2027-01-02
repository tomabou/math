import NR15.Flag.RampRecord
import NR15.Flag.RampKeep
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

def band (p : Level.Sound N x) (q : Fold.Slot x) (c : Bool) (o t : ℕ) :=
  Debt.use o t (Ridge.allot p q c)

def area (K R : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) (o t : ℕ) :=
  K*band p q true o t + R*band p q false o t

def account (K R h : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) (X : Debt.Rule) (o t : ℕ) :=
  Debt.value X (area K R p q o t) (K*h) o t

theorem band_add (p : Level.Sound N x) (q : Fold.Slot x) (c : Bool) (o t n : ℕ) :
    band p q c o (t+n) = band p q c o t + band p q c (o+t) n :=
  Debt.concatenated ..

theorem area_add (K R : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) (o t n : ℕ) :
    area K R p q o (t+n) = area K R p q o t + area K R p q (o+t) n := by
  unfold area
  rw [band_add,band_add p q false]
  ring

theorem band_le (u : o+t ≤ Ridge.finish p q) (c : Bool) :
    band p q c o t ≤ 18*Ridge.rows p q c :=
  (Debt.use_mono (q:=Ridge.allot p q c) (o:=0) (n:=Ridge.finish p q)
    (Nat.zero_le o) (by rw [zero_add];exact u : o+t ≤ 0+Ridge.finish p q)).trans
      (Ridge.allotted p q c)

theorem area_le (u : o+t ≤ Ridge.finish p q) :
    area K R p q o t ≤ 36*Ridge.load K R p q := by
  refine (Nat.add_le_add (Nat.mul_le_mul_left K (band_le u true))
    (Nat.mul_le_mul_left R (band_le u false))).trans ?_
  refine le_trans ?_ ((Nat.mul_le_mul_left 18 (Ridge.global_le K R p q)).trans_eq
    (show 18*(2*Ridge.load K R p q) = 36*Ridge.load K R p q by ring))
  unfold Ridge.globalPrice
  exact le_of_eq (by ring)

theorem account_le (u : o+t ≤ Ridge.finish p q) :
    account K R h p q X o t ≤
      36*Debt.value X (Ridge.load K R p q) (K*h) o t :=
  (Debt.optimal ..).scaled (area_le u) (by decide)

theorem account_add :
    account K R h p q X o t + account K R h p q X (o+t) n ≤ account K R h p q X o (t+n) :=
  Debt.apportion X (area_add K R p q o t n).ge (K*h) o t n

theorem account_first :
    Debt.value X (area K R p q o (t+n)) (K*h) o t ≤ account K R h p q X o (t+n) :=
  Debt.first_le X le_rfl (K*h) o t n

theorem account_more (w : Debt.Map X Y₀ o o t) :
    account K R h p q Y₀ o t ≤ account K R h p q X o t :=
  w.le _ _

def law (D₀ : ℕ → Stroke F N) := Pulse.rule (Lace.events (Stroke.entry ∘ D₀))

theorem Preserve.law (u : Preserve n T₀ T₁ D₀ D₁ T T') (a₀ : o+t ≤ n) :
    Debt.Map (Ramp.law D₁) (Ramp.law D₀) o o t := by
  apply Pulse.copies
  intro j w
  simp only [Lace.events,Function.comp_apply,u.effect _ ((Nat.add_lt_add_left w o).trans_le a₀)]

theorem area_price (u : o+t ≤ Ridge.finish p q)
    (g : Chamber.Means δ p K R h S L J l) {a₀ : Mix.Shelf}
    (w : Mix.Orderly a₀) (e₀ : ∀ c, (Mix.get a₀ c).1 ≤ 6*band p q c o t) :
    Cloth.Model K R S (area K R p q o t) (Ridge.rows p q) a₀ := by
  have r : 108 ≤ S := by have := g.level;have := g.work;omega
  refine ⟨Ridge.large p q,Ridge.local_width g.dims g.dark p q,?_,?_,w⟩
  · intro c
    refine (e₀ c).trans ((Nat.mul_le_mul_left 6 (band_le u c)).trans ?_)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul r (Ridge.local_width g.dims g.dark p q c)
  intro c
  refine (Nat.mul_le_mul (e₀ (!c)) (Ridge.local_width g.dims g.dark p q c)).trans ?_
  rw [Nat.mul_assoc,Nat.mul_comm (band _ _ _ _ _)]
  apply Nat.mul_le_mul (by omega)
  cases c
  · exact Nat.le_add_right _ _
  exact Nat.le_add_left _ _

end NR15.Flag.Aux.Ramp
