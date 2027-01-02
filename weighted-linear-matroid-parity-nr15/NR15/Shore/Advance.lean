import NR15.Shore.Packet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}



variable (e : Receipt τ T c L J l₀ v d k z D)
include e

theorem replay_at :
    ∃ (β : Spin.Structure (Fin n)), ∃ q B,
      Replayed β q (prior n z D).1 (Retie.next n (prior n z D).2 (prior n z D).1.2) B := by
  obtain ⟨_,β,q,B,w⟩ := e.slice (newer:=fun _ => false)
  exact ⟨β,q,B,w.tape⟩

theorem marked_at :
    Cedar.Legal n (pressed n z D).2.1 ∧ Sorted n (pressed n z D).2.1 := by
  obtain ⟨_,c₀,_⟩ := rows_at e
  obtain ⟨_,_,_,r⟩ := replay_at e
  obtain ⟨_,g⟩ := r.kept
  have y := Cedar.legal g r.size
  exact ⟨y,(c₀.trim (stripped e).2).retie (prior n z D).1.2⟩

set_option maxHeartbeats 1200000 in
theorem region_pass (o : Regrade.Origin n out)
    (r : ∀ k < out.2.1.1, Pine.Earlier n out.2.1 (Old.area n out.2.1 k) out.2.1.1)
    (u : Floors out.2.1 (slips z) cap 2)
    (w : ∀ i, 0 < cap i → out.1.2 i.val = D.2 i.val) :
    Floors out.2.1 (pressed n z D).2.1 cap 3 := by
  obtain ⟨_,s,α,g⟩ := rows_at e
  obtain ⟨β,b⟩ := e.archived
  have t := (stripped e).2
  have m := s.trim t
  have y := lic b
  have a := u.erase (by decide) o.wide o.distinct t (Pine.fromSorted (Z:=Set.univ) (y.valid m)).1
  have p : ∀ i, 3 ≤ cap i → out.1.2 i.val = (prior n z D).1.2 i.val := by
    intro i h
    exact (w i (by omega)).trans (price g (fun _ l z => u.no_tiny
      (by decide) o.wide (by omega) l z)).symm
  have j : Initial (proxy (prior n z D).1 (prior n z D).2) n (region (prior n z D).2 cap 3) :=
    a.fair (X:=proxy out.1 out.2.1) (Y:=proxy (prior n z D).1 (prior n z D).2) (by decide)
      o.lawful y m r (fun i d => ⟨o.better i d,o.narrow i d⟩) p
  obtain ⟨_,_,_,k₀,_⟩ := b.stored
  have v₁ : Pine.Verified n (prior n z D).1 (prior n z D).2 :=
    ⟨_,_,_,_,_,b.length,k₀⟩
  obtain ⟨_,_,_,v₂⟩ := replay_at e
  have u₀ := Passage.stay (Pine.retain_any v₁ v₂ j)
  obtain ⟨l₁,l₂⟩ := marked_at e
  exact a.renew (by decide) u₀ (Pine.fromSorted (Z:=Set.univ) (l₁.valid l₂)).1


end NR15.Root.High.Logbook
