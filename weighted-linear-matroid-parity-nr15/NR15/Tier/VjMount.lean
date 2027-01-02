import NR15.Tier.ViMount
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


theorem at_slot (a : Charted n κ χ z) (w : Held n κ κ' d₀)
    (h : ∀ i, d₀ i ≤ depthOf z i) (u : k < κ'.1) (x : i ∈ Old.area n κ' k)
    (p : mountSlot κ' i k ≤ d₀ i) : ∃ o, Mount n κ κ' o k := by
  obtain ⟨o,b,c,t⟩ := a.event (k:=mountSlot κ' i k) (Nat.succ_pos _) (p.trans (h i))
  obtain ⟨l,r⟩ := w o b i c (t ▸ p)
  have g := c
  rw [r.zone] at g
  have q := t.trans (r.rank _ c)
  have e : k = l := by
    rcases lt_trichotomy k l with s|s|s
    · exact ((Charted.strict s x).ne q).elim
    · exact s
    exact ((Charted.strict s g).ne q.symm).elim
  exact ⟨o,e.symm ▸ r⟩

theorem in_limit (a : Charted n κ χ z) (u : k < κ.1)
    (x : i ∈ Old.area n κ k) (c : j ∈ Old.area n κ k)
    (p : mountSlot κ i k ≤ limit z T i) : mountSlot κ j k ≤ limit z T j := by
  have b := a.above_eq u x
  have g := a.above_eq u c
  have := a.same_count u x c
  have e : 0 < mountSlot κ i k := Nat.succ_pos _
  unfold limit at *
  omega

theorem trans_limit (a : Charted n κ χ z) (w : Held n κ κ' (limit z T))
    (u : k < κ'.1) (p : Protected n κ' (limit z T) k) :
    ∀ j ∈ Old.area n κ' k, mountSlot κ' j k ≤ limit z T j := by
  obtain ⟨i,x,c⟩ := p
  obtain ⟨o,g⟩ := at_slot a w (fun _ => Nat.sub_le _ _) u x c
  rw [← g.zone] at x ⊢
  intro j y
  rw [← g.rank _ y]
  exact in_limit a g.old x y ((g.rank _ x).le.trans c)

theorem Held.shorter {d₁ : Fin n → ℕ} (w : Held n κ κ' d₀) (h : ∀ i, d₁ i ≤ d₀ i) :
    Held n κ κ' d₁ := fun _ u i x p => w _ u i x (p.trans (h i))

theorem Held.limit (w : Held n κ κ' (fun i => depthOf z i - (2*T+2))) :
    Held n κ κ' (Prefixes.limit z T) :=
  w.shorter (fun i => Nat.sub_le_sub_left (by omega) _)

theorem safe_from (a : Charted n κ χ z)
    (w : Held n κ κ' (fun i => depthOf z i - (2*T+2)))
    (d : Cedar.Distinct n κ) (g : Wide n κ) : Safe n κ' (limit z T) := by
  constructor
  · intro k u h
    obtain ⟨i,x,v⟩ := h
    obtain ⟨o,p⟩ := at_slot a w.limit (fun _ => Nat.sub_le _ _) u x v
    rw [← p.zone]
    exact g _ p.old
  intro k u h e t
  obtain ⟨i,x,v⟩ := h
  obtain ⟨o,p⟩ := at_slot a w.limit (fun _ => Nat.sub_le _ _) (by omega : k < κ'.1) x v
  have f : mountSlot κ' i (k+1) ≤ depthOf z i - (2*T+2) := by
    have y : Glass.has κ' i.val k = true := x
    unfold mountSlot at *
    unfold limit at v
    rw [Glass.depth_succ,ite_eq_left y]
    omega
  have s : i ∈ Old.area n κ' (k+1) := e ▸ x
  obtain ⟨l,r⟩ := at_slot a w (fun _ => Nat.sub_le _ _) u s f
  have b : Old.pin n κ' k = Old.pin n κ' (k+1) := by simp only [Old.pin,t]
  have c := p.tip.trans (b.trans r.tip.symm)
  have y := d o p.old l r.old (p.zone.trans (e.trans r.zone.symm)) (by
    rw [a.tape.addr _ p.old,a.tape.addr _ r.old,c])
  subst l
  rw [← p.zone] at x
  exact (Charted.strict (Nat.lt_succ_self k) (i:=i) (by rwa [p.zone] at x)).ne
    ((p.rank _ x).symm.trans (r.rank _ x))

end Prefixes
end NR53.Repair.Actual.Middle.Veil
