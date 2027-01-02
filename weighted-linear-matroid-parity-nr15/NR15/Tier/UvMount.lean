import NR15.Tier.UuMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

namespace Intake
variable {w : Buffer F} {h : ℕ}

variable {I : Type} [Fintype I] {ν : Reprice.Task I n}

def Authorized (n d h : ℕ) [NeZero n] (z : Cabinet F) (τ : Account n) (φ : Fin n → Fin n)
    (X L : Set (Fin n)) (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (w : Buffer F) : Prop :=
  let μ := active n z w
  Order n d h z μ (book n d z μ w) (tickets n μ w) w.1.2.2 (fares n z μ w)
    X L τ φ K (ambient X (currentPin n z) (Uncut.change K M)) M

theorem chosen_same (r : ∀ i, g (g i) = g i) (i : Fin n) :
    i ∈ chosen g π p ↔ g i ∈ chosen g π p := by
  simp only [chosen,Set.mem_ofPred_eq,r]

set_option maxHeartbeats 850000 in
theorem Stored.authorized (a : Stored w d y τ φ (currentPin n y) X (Uncut.change K M))
    (h₀ : Admits n d h y τ X X₀ H₀ L) (u : Under m τ φ X₀ H₀ (rowBits n d))
    (r : Roots τ.root (currentPin n y) (shade n y) (evalAt n y.1.1.1.2) (piles n y) K M)
    (t : Sums (piles n y)) (l : Layered n y) (p : Anchored τ.root y)
    (x : X = chosen (currentPin n y) (leafPrice n y) τ.base)
    (b : Alt (Uncut.change K M)) (c : Graded (Uncut.change K M) (rowBits n d) Bool.not)
    (f : Fallen n z T y δ) (k : Charted n κ χ z) (e : Cedar.Distinct n κ) (d₀ : Wide n κ)
    (s : ∀ i ∈ X, τ.root i = Recording.label ν i) :
    Authorized n d h y τ φ X L K M w ∧ Clipped n y (active n y w) X := by
  let μ := active n y w
  have m : Marked X μ := x.symm ▸ a.marked h₀.proper
  have g : Region X τ.root φ (currentPin n y) :=
    u.region h₀.sub h₀.real (fun i => by rw [x];exact chosen_same r.fixed i) r
  have y₀ : (Repair.printed y).1.1 = n := congrArg Prod.fst h₀.size
  obtain ⟨α,P,A,q⟩ := produce y₀ h₀.proper g r m
  have j := q.clipped y₀ h₀.proper g r m t
  have p₀ := f.mask_economy k j e d₀ (trace_mask y₀ h₀.proper g r m l)
    (lit:=Retie.lit n d) (by rw [Retie.lit_bits,row_bits,h₀.size])
  have z₀ := a.lot h₀ m u g b c
  have z₁ := masked_permit z₀ q (Retie.lit_bits _ _) s p₀
  change Order n d h y μ _ _ _ _ X L τ φ K _ M ∧ _
  refine ⟨⟨z₀,z₁,r,p,fun _ h => a.late m h,?_,h₀.hidden,?_,?_⟩,j⟩
  · intro i hi
    by_contra! b
    rw [x] at hi
    exact hi ⟨i,b,rfl⟩
  · intro i j w
    exact ⟨(test_ambient w).1,(test_ambient w).2.2.1⟩
  intro i e
  rw [tickets,tab_in _ _ i.isLt,ite_eq_right (mt (m i).mp e)]

end Intake
end NR53.Repair.Actual.Middle.Veil
