import NR53.WideLabReleaseStamp

/-! Identify the charged session with any restoration of the same mask, and transport visible-axis certificates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}

open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}

open Postorder.Split Contacts.Remap
variable {U : Copy F} {D : Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

variable {τ₀ : Reprice.Task (Ordinary.Name p S) n} {board : Flip.Board F}
  {X Y : Upper (Fin n)}
  {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {Γ : V₀ → Spin.Structure (Fin n)}
  {a₀ t₀ : ℤ} {X₀ Y₀ : List (Fin n)} {M₀ : Form F (Fin n → F)} {q' : Fin n → ℤ}

theorem replay (g : Stamp A w L J S l τ₀ v (Spin.physical D₀)
      (twist X₀ s) (twist X₀ π) side₀)
    (x : Filled Γ X α univ) (y : Filled Γ Y β univ) (m : Upper.Align.Motion X Y)
    (j : α.Pairs (eitherWay τ₀)) (z₁ : α.zone = realm τ₀)
    (ys : β.uniform s)
    (a : Restored α X.hidden π s t a₀ t₀ H A₀ X₀ q D₀)
    (b : Restored β Y.hidden π s t a₀ t₀ H A₀ Y₀ q' M₀)
    (e : ∀ i, i ∈ X₀ ↔ i ∈ Y₀)
    (f : Flip.Encodes board (Spin.physical D₀) side₀)
    (paint : Branched.signs side₀ = twist X₀ s)
    (away : ∀ i ∉ realm τ₀, q i = twist X₀ π i)
    (visible : ∀ i ∈ V, (Branched.layout τ₀).leg (i,false) ∉ X.hidden)
    (d : ∀ i ∈ X.zone, i ∉ X.hidden → Sight side₀ cap i X.full age)
    (count : σ.count = β.nodes) (width : σ.width = n)
    (pr : ∀ i : Fin n, σ.prices i.val = twist X₀ π i)
    (sv : Saved (σ.session n u) β (twist Y₀ π) q' (twist Y₀ s) (Spin.physical M₀))
    (good : Correct σ.1)
    (mk : Deferred.Marks (σ.session n u) grades 0 β.nodes β.zone (twist Y₀ s))
    (r₀ : Script.Regular σ (twist X₀ s) grades) (z : σ.Match n u u₀) :
    Granted A w L J V S l (issue n r p v l board σ u₀) cap age := by

  have d₀ : D₀ = M₀ := same_form a b e
  have q₀ : α.zone = β.zone := x.zone.symm.trans (m.props.1.trans y.zone)
  have pairs : β.Pairs (eitherWay τ₀) := by
    rw [order_iff y,← pairs_iff m,← order_iff x]
    exact j
  have h : Branched.Aligned (Branched.layout τ₀) β :=
    ⟨q₀.symm.trans z₁,cycles_both pairs⟩
  rw [← same_twist π e,← same_twist s e,← d₀] at sv
  rw [← same_twist s e] at mk
  refine g.publish h (by rw [same_twist s e]; exact ys.change b.pairs) f paint ?_ ?_ count width pr sv good mk r₀ z
  · intro i k
    have w : i ∉ α.zone := by rwa [q₀]
    rw [b.fixed _ k,← a.fixed _ w]
    exact away _ (z₁ ▸ w)
  intro i w
  have g₀ := visible _ w
  have v₀ : (Branched.layout τ₀).leg (i,false) ∈ X.zone := by
    rw [x.zone,z₁]
    exact ⟨_,rfl⟩
  exact fill y (m.props.2.1 ▸ g₀) (moved m (d _ v₀ g₀))

end NR53.Wedge.Spin.Deferred.Ledger.Restore
