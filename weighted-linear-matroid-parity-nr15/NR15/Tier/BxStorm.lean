import NR15.Tier.BwStorm
import NR15.Flag.RRMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Retie
set_option maxHeartbeats 1700000 in
theorem interval (u : Taped (Listening rel Δ (ReadyAt σ ∅)) r o α π p s P A₀)
    (odd : ∀ i, s i % 2 = 1) (uni : α.uniform s)
    (start : σ.Start ∅ o α.zone π) (pre : Prior σ o α.zone C₀)
    (raw : FitsInside α A₀ J) :
    ∃ q P₁ A₁, Kept (Listening rel Δ (WrittenAt σ)) true o α π q s P₁ A₁ ∧
      FitsInside α A₁ J := by
  let A := silent F n
  have l : Legal p s A := silent_legal
  have a : (0:ℤ) + weight p [] = 0 := by simp [weight]
  have x : (1 : Ext F (Fin n → F)) = A₀ (Wedge.term F ([] : List (Fin n)).reverse) :=
    u.built.confined.one.symm
  obtain ⟨_,f⟩ := (u.built.reads 0 0 1).mpr ⟨[],blank_pick α,by simp [weight],by simp [weight],x⟩
  have v : vac (A.C (Wedge.term F ([] : List (Fin n)).reverse * 1)) ≠ 0 := by
    change vac (A.C (1*1)) ≠ 0
    rw [one_mul,Form.one,map_one]
    exact one_ne_zero
  have d := (root_tight (u.built.good.sound.bound f).1 l a v).1
  have ch : Chose ∅ α.zone A₀ 1 := ⟨[],List.nodup_nil,fun i => by simp,x⟩
  obtain ⟨Z,q,P₁,A₁,B,E,T,g,t,buf,showing⟩ := u.walk_heard odd f d ch start pre
  obtain ⟨H,h⟩ := g.exchange u.built odd l List.nodup_nil (by simp) f a v
  have y : Z = [] := List.Perm.eq_nil (g.selected List.nodup_nil x)
  subst Z
  rw [twist_nil,twist_nil] at t
  have leg := h.legal
  rw [List.append_nil,twist_nil,twist_nil] at leg
  obtain ⟨P₂,A₂,m,e⟩ := t.seal_heard odd uni (inner_legal α leg)
  have z : forestForm (outerBlock α H) A₂ = forestForm H A₁ := by
    apply Contacts.vac_unique
    intro v
    rw [← forestForm_vac _ m.clean.built.operator m.clean.built.confined.one,
      ← forestForm_vac _ t.built.operator t.built.confined.one,e,← Form.combine,partition_block]
  have r := rawAt m.clean.built (out_zero α H)
  rw [z,same_raw u.built h,silent_entry u.built.operator u.built.confined.one] at r
  exact ⟨q,P₂,A₂,m,fun i j b => (r i j b).symm.trans (raw i j b)⟩

end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

