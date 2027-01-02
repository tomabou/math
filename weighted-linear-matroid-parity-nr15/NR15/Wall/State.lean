import NR15.Wall.Entry
import NR15.Shoal.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wall

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Phys
open NR53.Wedge.Spin.Crop
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d : ℕ}
  {g a : Fin n → Fin n} {π p q : Fin n → ℤ} {i j : Fin n}
  {K C D G : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
  {Z₀ : List (Fin m)} {p₀ : Fin m → ℤ} {H₀ : Form F (Fin m → F)}
  {r : Middle.Layer F n}


open NR53.Front Matrix
variable {X : Meter.Source F n} {u u₁ : Bank.Old F n} {m₁ : Bank.Page} {k t : ℕ}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}

def Safe (X : Meter.Source F n) (φ : (Fin n → F) →ₗ[F] (Fin m → F))
    (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (H₀ : Form F (Fin m → F)) (p₀ : Fin m → ℤ) (Z₀ : List (Fin m))
    (u : Bank.Old F n) :=
  ∃ D M H, Roots X.root u.owner X.color u.price u.pile u.matrix M ∧
    Uncut.change u.matrix M = X.table ∧ Pulls D M W ∧
    Spin.physical H = outside u.owner u.matrix ∧
    Parity.Respond H₀ Z₀ p₀ H (φ.comp (colsMap D)) u.price u.owner

theorem compose (φ : (Fin n → F) →ₗ[F] (Fin m → F)) (D G : Matrix (Fin n) (Fin n) F) :
    φ.comp (colsMap (G*D)) = (φ.comp (colsMap D)).comp (colsMap G) := by
  apply LinearMap.ext; intro x
  change φ ((G*D)ᵀ *ᵥ x) = φ (Dᵀ *ᵥ (Gᵀ *ᵥ x))
  rw [Matrix.transpose_mul,Matrix.mulVec_mulVec]

theorem start {s₀ : Fin m → ℤ} (v : Roots X.root u.owner X.color u.price u.pile u.matrix W)
    (e : Uncut.change u.matrix W = X.table)
    (w : Exterior u.owner u.price u.matrix)
    (a : Legal p₀ s₀ H₀)
    (b : Bridge.Narrow (φ.comp (colsMap (1 : Matrix (Fin n) (Fin n) F))) u.price p₀) :
    Safe X φ W H₀ p₀ Z₀ u := by
  have h := Branched.physical_eq (outside_alt u.owner v.alt)
  exact ⟨1,W,_,v,e,Pulls.ident _,h,Parity.first a (legal h w) b⟩

theorem step (z : Meter.Step X u u₁ m₁ i) (y : Safe X φ W H₀ p₀ Z₀ u) :
    Safe X φ W H₀ p₀ Z₀ u₁ := by
  obtain ⟨r,f,e,_⟩ := z.slot.actual
  obtain ⟨D,M,H,v,l,g,h,s⟩ := y
  rw [f.first,f.money,← e] at v
  obtain ⟨a,b,c⟩ := f.divided.refine v
  rw [f.first] at h
  rw [f.first,f.money] at s
  have p := Branched.physical_eq (outside_alt r.child a.alt)
  refine ⟨r.change * D,r.inverseOn M,matrixForm (outside_alt r.child a.alt),?_,?_,(r.inverseOn_pulls M).comp g,?_,?_⟩
  · rw [f.next,f.cost,f.grid,← e];exact a
  · rw [f.grid];exact c.trans l
  · rw [f.next,f.grid];exact p
  · rw [f.next,f.cost,compose];exact release r h p b s

theorem train {S E : Set (Fin n)} {g : Mem Bank.Page}
    (q : Pursuit.Train X S g d u u₁ i E k t) (w : Safe X φ W H₀ p₀ Z₀ u) :
    Safe X φ W H₀ p₀ Z₀ u₁ := by
  induction q with
  | one _ _ h _ => exact step h w
  | more _ _ h _ ih => exact ih (step h w)

theorem route {g : Mem Chain.Strip}
    (q : Descent.Route X g d u u₁ k t) (w : Safe X φ W H₀ p₀ Z₀ u) :
    Safe X φ W H₀ p₀ Z₀ u₁ := by
  induction q with
  | nil => exact w
  | cons f _ ih =>
    obtain ⟨_,_,_,v,_⟩ := f.data
    exact ih (train v w)


end NR15.Wall
