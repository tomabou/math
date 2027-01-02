import NR15.Flag.MatchingRules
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


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


open NR15.Filtered NR15.Root.Slice NR15.Root.Needles
open Spin.Deferred.Nested Spin.Deferred.Nested.Cut
variable {m : Menu n} {J K : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}
    {N H a : ℕ} {lit : Mem Bool}
    {x : Tableau F} {ρ ψ : Fin n → Fin n}


theorem universal {D : Fin n → ℕ} (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (d : Cedar.Distinct n κ) (g : Wide n κ) : Safe n η D := by
  constructor
  · intro k u h
    obtain ⟨o,p⟩ := placed b a u (b.tape.pivot _ u)
    rw [p.zone]
    exact g _ p.new
  intro k u h e t
  have u₀ : k < η.1 := Nat.lt_of_succ_lt u
  obtain ⟨o,p⟩ := placed b a u₀ (b.tape.pivot _ u₀)
  obtain ⟨l,r⟩ := placed b a u (b.tape.pivot _ u)
  have c : Old.pin n η k = Old.pin n η (k+1) := by simp only [Old.pin,t]
  have f := p.tip.symm.trans (c.trans r.tip)
  have y := d o p.new l r.new (p.zone.symm.trans (e.trans r.zone)) (by
    rw [a.tape.addr _ p.new,a.tape.addr _ r.new,f])
  subst l
  have x := b.tape.pivot _ u₀
  exact (Charted.strict (Nat.lt_succ_self k) x).ne
    ((p.rank _ x).trans (r.rank _ (e ▸ x)).symm)

theorem settled (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (a : Charted n κ χ y) (b : Charted n (logbook y) χ₁ y)
    (d : Cedar.Distinct n κ) (q : Wide n κ) :
    axisChange ρ (Observed.stack n y).2.1 = 1 ∧
    ∀ i, Actual.Gauge.rawFee n (Observed.stack n y).2.2 i = leafPrice n y i := by
  have p := fun i => idle (i:=i) g h b (universal (D:=fun _ => 1) a b d q) Nat.zero_lt_one
  exact ⟨Matrix.ext (fun i => (p i).1.row),fun i => (p i).2⟩

namespace Rows
variable (u : Rows n κ η)
include u

theorem depth (h : Depth n κ (Weave.marked N H b χ κ) T) :
    Depth n η (Weave.marked N H b χ η) T := by
  intro i
  apply le_trans _ (h i)
  apply card_le_card_of_injOn u.g
  · intro k v
    obtain ⟨s,g,l⟩ := mem_filter.mp v
    have r := u.exit k (mem_range.mp s)
    refine mem_filter.mpr ⟨mem_range.mpr r.old,?_,r.zone.symm ▸ l⟩
    rwa [Weave.marked,r.zone,r.tip]
  intro k s l t e
  rw [← u.right k (mem_range.mp (mem_filter.mp s).1),
    ← u.right l (mem_range.mp (mem_filter.mp t).1),e]

theorem transfer {γ' : Upper (Fin n)} {δ' : Bool} {p' : Fin n → ℤ}
    {P' : FamilyOut F (Fin n)} {A' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (a : Upper.Kept (A₁).Known δ 0 γ f π p (signs χ) P A₀)
    (b : Upper.Kept (A₂).Known δ' 0 γ' ψ π p' (signs χ₁) P' A')
    (x : κ.1 = γ.nodes) (y : η.1 = γ'.nodes)
    (q : Ripe γ) (r : Ripe γ') (v : Tidy.Invoice n κ ν W) : Tidy.Invoice n η ν W := by
  have t (k) (h : k < κ.1) : lengthAt (A₁) k = lengthAt (A₂) (u.f k) := by
    have j := (Needles.straight a q x).2 k h
    have i := (Needles.straight b r y).2 _ (u.forward h)
    have p := (u.enter k h).time
    change (κ.2.1.2 k).2.2.2.1 = (η.2.1.2 (u.f k)).2.2.2.1
    omega
  exact u.ticket t (u.synchronized t (fun _ => verdict a x) (fun _ => verdict b y)) v

end Rows

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

