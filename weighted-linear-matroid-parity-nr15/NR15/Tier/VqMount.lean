import NR15.Tier.VpMount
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


theorem back (a : Mount n κ κ' k l) : Mount n κ' κ l k :=
  ⟨a.new,a.old,a.zone.symm,a.tip.symm,a.time.symm,a.same.symm,
    fun i y => (a.rank i (by rwa [a.zone])).symm⟩

theorem unique (b : Match.Straight n χ₁ κ') (x : Mount n κ κ' k l) (y : Mount n κ κ' k o) :
    l = o := by
  have g := b.pivot _ x.new
  have p := g
  rw [← x.zone] at p
  have m := p
  rw [y.zone] at m
  have v := (x.rank _ p).symm.trans (y.rank _ p)
  rcases lt_trichotomy l o with h|h|h
  · exact ((Charted.strict h g).ne v).elim
  · exact h
  exact ((Charted.strict h m).ne v.symm).elim

theorem transfer_keep (h : Mount n κ κ' k l) (u : Keep κ ν d₀ k) : Keep κ' ν d₀ l := by
  obtain ⟨c,i,x,d⟩ := u
  exact ⟨by rwa [← h.zone],i,by rwa [← h.zone],by rwa [← h.rank _ x]⟩

theorem same_product (a : Charted n κ χ z) (b : Match.Straight n χ₁ κ')
    (v : Held n κ κ' (limit z T)) :
    chain (Reel.step n κ) (Keep κ ν (limit z T)) κ.1 =
      chain (Reel.step n κ') (Keep κ' ν (limit z T)) κ'.1 := by
  apply Filtered.reorder (R:=Mount n κ κ')
  · intro k h c
    obtain ⟨i,x,t⟩ := c.2
    obtain ⟨l,w⟩ := v _ h _ x t
    exact ⟨l,w.new,transfer_keep w c,w⟩
  · intro k h c
    obtain ⟨i,x,t⟩ := c.2
    obtain ⟨l,w⟩ := at_slot a v (fun _ => Nat.sub_le _ _) h x t
    exact ⟨l,w.old,transfer_keep (back w) c,w⟩
  · exact fun _ _ x => x.step
  · exact fun _ _ _ x y => unique b x y
  · exact fun _ _ _ x y => unique a.tape (back x) (back y)
  intro k l r o x y h s
  apply (b.ordered.localAt l x.new).comm (b.ordered.localAt o y.new)
  apply Set.disjoint_left.mpr
  intro i p t
  have g := Charted.strict s p
  rw [← x.zone] at p
  rw [← y.zone] at t
  rw [← x.rank _ p,← y.rank _ t] at g
  exact (Charted.strict h t).not_ge g.le

theorem end_comm (a : Charted n κ χ z)
    (v : ∀ i : Fin n, 0 < limit z T i → Rests G i) :
    Commute G (chain (Reel.step n κ) (Keep κ ν (limit z T)) κ.1) := by
  have f : Forest.Block {i : Fin n | limit z T i = 0} G := by
    intro i j h
    change _ ∧ _
    refine ⟨?_,?_⟩
    · change limit z T i = 0
      by_contra g
      exact h (by rw [Matrix.sub_apply,(v _ (Nat.pos_of_ne_zero g)).row,sub_self])
    change limit z T j = 0
    by_contra g
    exact h (by rw [Matrix.sub_apply,(v _ (Nat.pos_of_ne_zero g)).col,sub_self])
  apply Filtered.commute
  rintro k u ⟨_,i,x,p⟩
  apply f.comm (a.tape.ordered.localAt k u)
  apply Set.disjoint_left.mpr
  intro j e y
  exact (in_limit a u x y p).not_gt (by rw [show limit z T j = 0 from e];exact Nat.succ_pos _)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
