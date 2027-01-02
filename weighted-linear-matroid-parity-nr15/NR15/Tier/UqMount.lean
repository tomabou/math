import NR15.Cedar.Unique
import NR15.Tier.UpMount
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

theorem trace_mask (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Region X root f (currentPin n z))
    (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : Marked X μ) (s : Layered n z) :
    ∃ xs, Stack n (bundle z μ) xs ∧ Ribbon (shade n z) X (xs.map Bands.stamp) := by
  obtain ⟨Y,a⟩ := t.shelfFamily
  have c := masked q e v t.fixed u
  have h : ∀ j ∈ centers (currentPin n z) X, Tier 0 (shade n z) (piles n z)
      (part (currentPin n z) j) j := by
    intro j hj
    have r := s j
    rw [hj.2] at r
    exact r
  obtain ⟨xs,g,r⟩ := tier_ribbon (T:=Y) (π:=leafPrice n z) (b₀:=Collect.start (mask z μ))
    c (fun _ w => a _ w.2) h (by
      intro k _ i w
      rw [leafPrice,startPrices,show currentPin n z i = k from w]
      exact ⟨t.valid _,rfl⟩) (Nat.lt_succ_self _)
  have j := g.length
  change 0+xs.length = (bundle z μ).1 at j
  rw [zero_add] at j
  refine ⟨xs,⟨j.symm,g.has _ (.refl _)⟩,?_⟩
  have d := r.list
  rwa [show currentPin n z ⁻¹' centers (currentPin n z) X = X from Set.ext (marked_mem v t.fixed)] at d

variable {lit : Mem Bool}

theorem distinct_eco (d : Cedar.Distinct n κ) (w : Bands.Compact n lit κ) :
    Economy n lit κ := by
  refine ⟨w,?_⟩
  intro i j l b r v
  have q : badge n lit κ i = badge n lit κ j := by rw [badge,badge,r,v]
  exact l.ne (d i (l.trans b) j b r (w.same b l.le q).2)

theorem Fallen.mask_economy (a : Charted n κ χ z) (v : Fallen n z T y δ)
    (s : Clipped n y μ X) (u : Cedar.Distinct n κ) (w : Wide n κ)
    (r : ∃ xs, Stack n (bundle y μ) xs ∧ Ribbon (shade n y) X (xs.map Bands.stamp))
    (e : Bands.colors n lit = shade n y) : Economy n lit (bundle y μ) := by
  apply distinct_eco
  · intro o b t l m d
    obtain ⟨k,h⟩ := v.lower a s _ b
    obtain ⟨j,g⟩ := v.lower a s _ l
    have d₀ : k = j := by
      apply u _ h.old _ g.old (h.zone.trans (m.trans g.zone.symm))
      rw [a.tape.addr _ h.old,a.tape.addr _ g.old,h.tip,g.tip,← s.tape.tape.addr _ b,
        ← s.tape.tape.addr _ l,d]
    subst j
    exact h.unique s.tape g
  obtain ⟨xs,j,k⟩ := r
  refine ⟨X,xs,j,e.symm ▸ k,?_⟩
  intro d h
  obtain ⟨o,b,l⟩ := slot_of j.2 h
  obtain ⟨k,g⟩ := v.lower a s _ b
  rw [← l]
  change ¬ Fold.Tiny (Old.area n (bundle y μ) o)
  rw [← g.zone]
  exact w k g.old

end NR53.Repair.Actual.Middle.Veil
