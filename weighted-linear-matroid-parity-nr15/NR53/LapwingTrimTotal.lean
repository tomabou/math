import NR53.InitLabPeriodNormalize
import NR53.OrioleMateBoundary
import NR53.DunlinWaveOpen

/-! The normalization used in the search may redistribute a price between the two ordinary legs, but the sum read from the executed trim is invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}

theorem Screen.totals [NeZero n] (r : Screen w c a π p s L A C D z X P A₀)
    (e : Boundary w c μ L) (odd : ∀ i, s i % 2 = 1)
    (fee : ∀ i, π i = fees i.val) :
    let price := rawFee n (trim n (extract z) fees).2.2
    (∀ i j, μ i = j → μ j = i → price i + price j = π i + π j) ∧
    (∀ i ∉ L, price i = π i) := by
  obtain ⟨xs,k,_,u,Y,Q,v,h,pa⟩ := Mixed.forest r.tape odd
  have left := r.lower.along h
  have cover := h.zone.trans r.cover
  have d := v.partners (left.large e) (left.swaps e cover v)
  have path := Reduce.stack u (r.length.trans k.symm)
  have f : Reduce.Peel.Gathers μ (Fold.fold xs) π (trim n (extract z) fees) :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  dsimp only
  rw [show rawFee n (trim n (extract z) fees).2.2 = posted (Fold.fold xs) π from funext f.2.2]
  refine ⟨fun i j m t => Mixed.pair_sum d m t,?_⟩
  intro i m
  rw [posted,no_change v.under (by rw [cover];exact m),add_zero]

structure Unmixed (τ : Reprice.Task (Ordinary.Name m S₀) n) (c : Stock F)
    (μ : Fin n → Fin n) : Prop where
  flags : ∀ i j, Recording.label τ i = Recording.label τ j →
    c.virtual i.val = c.virtual j.val
  hidden : ∀ i, c.virtual i.val = true → μ i = i
  outer : ∀ i ∉ Restart.realm τ, μ i = i
  visible : ∀ i ∈ Restart.realm τ, c.virtual i.val ≠ true →
    ∀ j, Recording.label τ j = Recording.label τ i → j ≠ i → μ i = j

/-! Combining frozen hidden prices and the normalized exterior gives exactly the original rates, for every real label and every singleton. -/
theorem Unmixed.rates {π₀ : Fin n → ℤ} (u : Unmixed τ c μ)
    (zone : X.zone = Restart.realm τ)
    (hid : ∀ i, i ∈ X.hidden ↔ c.virtual i.val = true)
    (orig : Rates (Branched.layout τ) J₀ costs L₀ π₀)
    (plain : ∀ i, c.virtual i.val ≠ true → π i = π₀ i)
    (pair : ∀ i j, μ i = j → μ j = i → π' i + π' j = π i + π j)
    (unit : ∀ i ∉ Restart.realm τ, π' i = π i) :
    Rates (Branched.layout τ) J₀ costs L₀
      (blend (Function.Embedding.refl _) X π₀ π') := by
  constructor
  · intro k
    let i := τ.fst (.inl k)
    let j := τ.snd (.inl k)
    have a : i ∈ Restart.realm τ := ⟨(k,false),rfl⟩
    have b : j ∈ Restart.realm τ := ⟨(k,true),rfl⟩
    have y : Recording.label τ i = Recording.label τ j := by simp [i,j,Recording.label]
    have eq := u.flags i j y
    rw [← orig.pair]
    change blend _ X π₀ π' i + blend _ X π₀ π' j = π₀ i + π₀ j
    by_cases l : c.virtual i.val = true
    · rw [blend_hidden ((hid _).mpr l),blend_hidden ((hid _).mpr (eq.symm.trans l))]
      rfl
    have r : c.virtual j.val ≠ true := fun h => l (eq.trans h)
    have ne : i ≠ j := τ.diff _
    rw [blend_ordinary (mt (hid _).mp l),blend_ordinary (mt (hid _).mp r),
      pair _ _ (u.visible _ a l _ y.symm ne.symm) (u.visible _ b r _ y ne),
      plain _ l,plain _ r]
  intro i
  have e : (Branched.layout τ).unit i ∉ Restart.realm τ := Restart.unit_out _ _
  have k : (Branched.layout τ).unit i ∉ X.hidden :=
    fun t => e (zone ▸ X.hidden_subset t)
  rw [blend_ordinary k,unit _ e,plain _ (mt (hid _).mpr k),orig.solo]

end NR53.Branched.Rescan.Period
