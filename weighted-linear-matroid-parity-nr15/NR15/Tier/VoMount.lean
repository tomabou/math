import NR15.Tier.VnMount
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

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}


def Keep (κ : Replace.Packet F) (ν : Fin n → Prop) (d₀ : Fin n → ℕ) (k : ℕ) :=
  Pine.Calm ν (Old.area n κ k) ∧ Protected n κ d₀ k

def Bottom (κ : Replace.Packet F) (ν : Fin n → Prop) (d₀ : Fin n → ℕ) : Set ℕ :=
  {k | k < κ.1 ∧ Keep κ ν d₀ k}

theorem Keep.earlier (b : SameBand κ d₀) (s : Reel.Orderly n κ)
    (v : k < κ.1) (w : Keep κ ν d₀ k) (e : l < k)
    (h : i ∈ Old.area n κ k) (m : i ∈ Old.area n κ l) : Keep κ ν d₀ l := by
  have p := (s.monotone l k e v).resolve_right (fun d => Set.disjoint_left.mp d h m)
  obtain ⟨a,j,q,f⟩ := w
  exact ⟨a.sub p,i,m,(Charted.strict e m).le.trans (b.common k v j q i h f)⟩

theorem cared (a : Charted n κ χ z) (b : Match.Straight n χ₁ κ')
    (v : Held n κ κ' (limit z T)) (s : Pine.Condition n (replica n π κ) ν)
    (u : Cedar.Legal n κ') (d : Canopy.Sorted n κ')
    (e : ∀ i : Fin n, 0 < limit z T i → x.2 i.val = π i) :
    Cedar.Initial (proxy x κ') n (Bottom κ' ν (limit z T)) := by
  refine ⟨fun _ p => p.1,?_,?_⟩
  · rintro k ⟨h,c⟩ l w i f r
    exact ⟨w.trans h,c.earlier (SameBand.fresh a v) b.ordered h w f r⟩
  rintro k ⟨h,c⟩
  obtain ⟨i,l,m⟩ := c.2
  obtain ⟨o,y⟩ := at_slot a v (fun _ => Nat.sub_le _ _) h l m
  have g : Pine.Calm ν (Old.area n κ o) := by rw [y.zone];exact c.1
  have r := Pine.fromSorted (Z:=Old.area n κ o) (u.valid d)
  have q := echo a b v y c.2
  refine Pine.pair_rules (X:=replica n π κ) (Y:=proxy x κ') (k:=o) (l:=k)
    ⟨s.valid,s.order _ y.old g⟩ ⟨u,r.2⟩ s.form r.1 y.old h (paired a b y) q ?_
    (s.rule o y.old g)
  intro j t
  change _ = x.2 j.val
  have t' : j ∈ Old.area n κ' k := by rwa [← y.zone]
  rw [e _ ((show 0 < mountSlot κ' j k from Nat.succ_pos _).trans_le
    (trans_limit a v h c.2 j t'))]
  exact dite_eq_left (Fin.isLt j)

theorem legal_kept (a : Upper.Kept (orderTag n κ).Known false 0 γ ψ π p (signs χ) P A₀)
    (r : Ripe γ) (c : κ.1 = γ.nodes) : Cedar.Legal n κ := by
  have d := Needles.straight a r c
  exact ⟨d.2,fun k h => ⟨_,d.1.pivot _ h,d.1.addr _ h⟩⟩

end Prefixes
end NR53.Repair.Actual.Middle.Veil
