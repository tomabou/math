import NR15.Flag.RailStatic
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

theorem placed (a : Charted n κ χ z) (b : Charted n κ' χ₁ z)
    (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    ∃ o, Mount n κ κ' k o := by
  obtain ⟨o,g,l,t⟩ := b.event (k:=mountSlot κ i k) (Nat.succ_pos _) (a.fit u x)
  have r (j : Fin n) (c : j ∈ Old.area n κ k) :
      j ∈ Old.area n κ' o ∧ mountSlot κ j k = mountSlot κ' j o := by
    have s := (a.align u x c)
    rw [t] at s
    exact b.marked g l (Nat.succ_pos _) s
  have eq : Old.area n κ k = Old.area n κ' o := by
    refine Set.Subset.antisymm (fun j c => (r j c).1) ?_
    intro j c
    have s := b.align g l c
    rw [← t] at s
    exact (a.marked u x (Nat.succ_pos _) s).1
  refine ⟨_,u,g,eq,?_,?_,?_,fun _ c => (r _ c).2⟩
  · apply Fin.ext
    rw [← a.tip u x,← b.tip g l,t]
  · rw [← a.tall_at u x,← b.tall_at g l,t]
  funext j
  by_cases c : j ∈ Old.area n κ k
  · rw [← a.delta_at u c,← b.delta_at g (r j c).1,(r j c).2]
  rw [not_ne_iff.mp (mt (a.tape.inside _ u j) c)]
  rw [eq] at c
  exact (not_ne_iff.mp (mt (b.tape.inside _ g j) c)).symm


theorem safe (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (d : Cedar.Distinct n κ) (g : Wide n κ) : Safe n η (depthOf z) := by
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

theorem held (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (d : Cedar.Distinct n κ) (g : Wide n κ) (w : Trace n η κ') :
    Held n κ κ' (depthOf z) := by
  obtain ⟨xs,m,s⟩ := w
  intro k u i x p
  obtain ⟨o,h⟩ := placed a b u x
  have q : Protected n η (depthOf z) o :=
    ⟨i,h.zone ▸ x,b.fit h.new (h.zone ▸ x)⟩
  obtain ⟨l,r⟩ := (safe a b d g).trim m s h.new q (fun _ v => b.fit h.new v)
  refine ⟨l,u,r.new,h.zone.trans r.zone,h.tip.trans r.tip,h.time.trans r.time,
    h.same.trans r.same,fun j y => (h.rank _ y).trans (r.rank _ ?_)⟩
  rwa [← h.zone]

theorem maps (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (d : Cedar.Distinct n κ) (g : Wide n κ) (w : Trace n η κ')
    (v : ∀ o < κ'.1, Old.pin n κ' o ∈ Old.area n κ' o) :
    (∀ k < κ.1, ∃ o, Mount n κ κ' k o) ∧
    (∀ o < κ'.1, ∃ k, Mount n κ κ' k o) := by
  have p := held a b d g w
  refine ⟨fun k h => p k h _ (a.tape.pivot _ h) (a.fit h (a.tape.pivot _ h)),?_⟩
  intro o h
  refine at_slot a p (fun _ => le_rfl) h (v _ h) ?_
  exact (Charted.bound h (v _ h)).trans ((trace_le w _).trans_eq (b.slots _).size.symm)

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
