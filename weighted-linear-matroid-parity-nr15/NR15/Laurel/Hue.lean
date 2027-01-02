import NR15.Laurel.Shade
import NR15.Laurel.Run
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

variable {t₀ : ℤ}

theorem Hue.added (a : Hue s t₀ v) (j : Fin n) {z : Mem F} (b : Hue s (s j) z)
    (w : ∀ i : Fin n, u i.val = v i.val + v j.val * z i.val) :
    Hue s t₀ u := by
  intro i h
  by_cases h₀ : v i.val = 0
  · have d := w i
    rw [h₀,zero_add] at d
    have g := mul_ne_zero_iff.mp (d ▸ h : v j.val * z i.val ≠ 0)
    exact (b _ g.2).trans (a _ g.1)
  exact a i h₀

theorem Hue.delta (a : Hue s (s i) v) : Hue s (s i) (fun j => v j - Replace.unit F i.val j) := by
  intro j h
  by_cases f : j = i
  · rw [f]
  exact a j (by simpa [Replace.unit,Fin.val_inj,f] using h)

theorem Hue.reverse (a : Hue s (s i) v) : Hue s (s i) (fun j => Replace.unit F i.val j - v j) := by
  intro j h
  by_cases f : j = i
  · rw [f]
  exact a j (by simpa [Replace.unit,Fin.val_inj,f] using h)

theorem Hue.moved (a : Hue s t₀ v) (d : k ≤ x.count)
    (g : ∀ b < x.count, Law n x b) (u : Paint x s) :
    Hue s t₀ ((Refill.tag x n).product k v) := by
  induction k generalizing v with
  | zero => exact a
  | succ b ih =>
    have e : b < x.count := d
    change Hue s t₀ ((Refill.tag x n).product b (gate n x b v))
    apply ih _ e.le
    refine a.added _ (u b e).delta ?_
    intro i;rw [action e,(g b e).pin]

theorem Hue.inverse (a : Hue s t₀ v) (d : k ≤ x.count)
    (r : Run x y σ) (u : Paint y s) : Hue s t₀ (σ.inverseAt k v) := by
  induction k with
  | zero => exact a
  | succ b ih =>
    have e : b < x.count := d
    refine (ih e.le).added _ (u b (e.trans_eq r.count)).reverse ?_
    intro i;rw [redress (e.trans_eq r.length.symm),r.chip e,r.here e,(r.fresh b e).pin]


end NR15.Laurel
