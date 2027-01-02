import NR15.Tier.SjBudget

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}


structure Positioned (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (X : Set (Fin n))
    (C : Matrix (Fin n) (Fin n) F) (β : Spin.Structure (Fin n)) (Q : Fin n → ℤ)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F)
    (N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  nested : Contained (currentPin n z) β
  link : Retie.Between (shade n z) (evalAt n z.1.1.1.2) Q (Gauge.relabel M G) N D
  localD : Internal (currentPin n z) D
  inject : Function.Injective N
  chart : Uncut.change (transport D K) N = transport G (Uncut.change K M)
  scope : ScopeEq X (currentPin n z) (transport G C) (Uncut.change (transport D K) N)
  unchanged : ∀ i ∉ X, ∀ j ∉ X, Uncut.change K M i j = Uncut.change (transport D K) N i j
  inside : ∀ i ∈ X, N (axis F i) = mat B (axis F i)
  outside : ∀ i ∉ X, N (axis F i) = M (axis F i)

theorem relabel_injective (v : IsUnit G) (m : Function.Injective M) :
    Function.Injective (Gauge.relabel M G) := by
  have t : IsUnit Gᵀ := by rwa [Matrix.isUnit_transpose]
  exact m.comp (Matrix.mulVec_injective_iff_isUnit.mpr t)

set_option maxHeartbeats 800000 in
theorem arrange (a : Extracted z μ X root (Uncut.change K M) M α Y A)
    (r : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (v : Region X root f (currentPin n z)) (e : Branched.Aligned book α)
    (m : ScopeEq X (currentPin n z) C (Uncut.change K M))
    (s : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
    (c : shade n z = rowBits n w.file.rows) :
    ∃ N, Positioned z K M X C β Q B G (D₁ * D₀) N := by
  have y := u.joined.motion
  have t := a.kept.taped.built
  have sub : Contained (currentPin n z) β := fun i j h => a.keyed.local _ _ (y.move.nest _ _ h)
  have j := u.joined
  rw [← c] at j
  have b := merged j s.stage
  have l := guided y.gauge e t a.keyed
  obtain ⟨_,k⟩ := j.kept
  have loc := b.pull.recover (local_built k.taped.built sub)
    (mat_bij y.target (vac_ne y.into.one)).1
    (local_relabel (local_built t a.keyed.local) l)
  have d := y.localGauge
  have u₀ := t.confined
  have w₀ := y.into
  rw [a.zone] at d u₀ w₀
  obtain ⟨N,h,x,q⟩ := stretch_rows v u₀ w₀ (fun _ g => a.entry g) r.localMap d b.pull
  have chart : Uncut.change (transport (D₁ * D₀) K) N = transport G (Uncut.change K M) := by
    rw [h.change,Gauge.relabel_chart]
  refine ⟨N,sub,⟨b.unit,h,b.keep,b.shade⟩,loc,pulls_injective h (relabel_injective y.gauge.unit r.inject),
    chart,?_,?_,x,q⟩
  · rw [chart]
    exact raised m d l
  rw [chart]
  exact fun i u j t => (outer_change d i u j t).symm

end NR53.Repair.Actual.Middle.Veil
