import NR15.Wall.State
import NR15.Shoal.Cut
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


open NR53.Front
variable {X : Meter.Source F n} {u u₁ : Bank.Old F n} {m₁ : Bank.Page} {k t : ℕ}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Branched.Restart NR53.Repair.Actual.Forest NR53.Skew.Hubs
open NR53.Phys.Reader NR53.Phys.Reader.Collect.ByOwner
variable {P₀ R₀ h : ℕ} {S : Selection R₀}
  {τ : Reprice.Task (Ordinary.Name P₀ S) n}
  {z : Cabinet F} {x : Tableau F} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {U : Matrix (Fin n) (Fin n) F}
variable [NeZero n]

open Matrix
theorem bound (a : Linked z K N x β p B G D κ A)
    (v : β.zone = realm τ)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (e : Spin.physical H = outside (currentPin n z) K) :
    Parity.LocalForm (currentPin n z) p (Parity.extra A (H.pull (colsMap D))) := by
  obtain ⟨_,k⟩ := a.kept
  have l := Retie.read_back k a.size a.blank (a.form.trans a.chart)
  apply part e a.localD
  · intro i j z
    exact l _ _ (fun m => z (a.sub _ _ m))
  intro i j c h
  by_cases m : i ∈ β.zone
  · exact a.legal i m j c h
  have r : i ∉ realm τ := v ▸ m
  exact (h ((l i j (fun z => m (Spin.Structure.member z).1)).trans
    (u.empty t a.localD r c))).elim

theorem terminal (a : Linked z K N x β p B G D κ A)
    (v : β.zone = realm τ)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (e : Spin.physical H = outside (currentPin n z) K)
    (b : Parity.Respond H₀ Z₀ p₀ H (φ.comp (colsMap C))
      (evalAt n z.1.1.1.2) (currentPin n z)) :
    Parity.Respond H₀ Z₀ p₀ A (φ.comp (colsMap (D*C))) p (currentPin n z) := by
  rw [compose]
  exact b.lower (fun _ _ h => h) (step_map a.localD a.shift.keep) (bound a v u t e)
    (fun _ _ _ => le_rfl)

theorem together (a : Linked z K M x β p B G D κ A)
    (v : Pulls C M W) (e : Uncut.change K M = U) :
    Pulls (D*C) (mat B) (Gauge.relabel W G) ∧
      Spin.physical (forestForm A B) = Repair.transport G U := by
  refine ⟨a.shift.pull.comp (fun w => v (Gᵀ *ᵥ w)),?_⟩
  rw [a.form,a.chart,a.shift.pull.change,Gauge.relabel_chart,e]

theorem base {A₀ : Mat F R₀ P₀} {L : Prices R₀ h} {w : Fin P₀ → ℤ}
    {J : Selection P₀} {v : Addr} {l : Ordinary.Answer}
    (e : Holds A₀ w L J S (Branched.layout τ) d v l x)
    (a : Linked z K N x β p B G D κ A) :
    BaseForm A₀ J S (Branched.layout τ) (Spin.physical (forestForm A B)) := by
  obtain ⟨_,_,b,c,_⟩ := e.form
  rwa [a.form,same_board c]


end NR15.Wall
