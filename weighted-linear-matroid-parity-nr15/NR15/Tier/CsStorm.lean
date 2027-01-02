import NR15.Tier.ChStorm
import NR15.Tier.CjStorm
import NR15.Tier.CnStorm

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

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


open Cedar


open Branched.Reduce Branched.Reduce.Peel

open Lobby

def span (i : Fin n) : List (Slip F (Fin n)) → ℤ
  | [] => 0
  | a::xs => span i xs + if i ∈ a.domain then a.width else 0

theorem insert_span (a : Slip F (Fin n)) (xs : List (Slip F (Fin n))) :
    span i (Fold.insert a xs) = span i (a::xs) := by
  cases xs with
  | nil => rfl
  | cons v xs =>
    rw [Fold.insert]
    split
    · rename_i h
      simp only [span,Fold.joined,h.2]
      by_cases x : i ∈ v.domain <;> simp [x,add_assoc]
    rfl

theorem fold_span : span i (Fold.fold xs) = span i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [Fold.fold,insert_span,span,span,ih]

theorem span_at (h : Read (orderTag n κ) 0 xs)
    (positive : ∀ k < κ.1, 0 < (κ.2.1.2 k).2.2.2.1) :
    span i xs =
    ((∑ k ∈ range xs.length, if Glass.has κ i.val k then (κ.2.1.2 k).2.2.2.1.toNat else 0 : ℕ):ℤ) := by
  induction xs with
  | nil => simp [span]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have y : Glass.has κ i.val xs.length = true ↔ i ∈ a.domain := h.1.area i
    have z : (κ.2.1.2 xs.length).2.2.2.1 = a.width := h.1.time
    rw [span,ih h.2,List.length_cons,sum_range_succ,Nat.cast_add,add_right_inj]
    by_cases b : i ∈ a.domain
    · rw [ite_eq_left b,ite_eq_left (y.mpr b),Int.toNat_of_nonneg (positive _ h.1.valid).le,z]
    rw [ite_eq_right b,ite_eq_right (mt y.mp b),Nat.cast_zero]

theorem budget (u : Trace n κ η) (w : Wide n κ)
    (pos : ∀ k < κ.1, 0 < (κ.2.1.2 k).2.2.2.1)
    (pos' : ∀ k < η.1, 0 < (η.2.1.2 k).2.2.2.1) :
    Lobby.allowance κ i.val = Lobby.allowance η i.val := by
  obtain ⟨xs,x,y⟩ := Matching.folded u w
  have t := fold_span (i:=i) (xs:=xs)
  rw [span_at x.2 pos,span_at y.2 pos',← x.1,← y.1] at t
  exact Int.ofNat_inj.mp t.symm

theorem through (v : Matching.Rows n κ η) :
    Lobby.allowance κ i.val = Lobby.allowance η i.val := by
  apply v.sums
  intro k h
  have q := v.enter k h
  rw [q.time]
  exact if_congr (Set.ext_iff.mp q.zone i) rfl rfl

theorem unchanged :
    Lobby.allowance (Retie.next n κ fees) i.val = Lobby.allowance κ i.val := by
  apply Finset.sum_congr rfl
  intro k h
  have u : k < κ.1 := mem_range.mp h
  unfold Glass.has
  rw [Matching.retie_eq (n:=n) u fees]

end Record
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} 
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

open NR15.Root NR15.Root.Needles NR53.Postorder.Split


open NR15.Watch NR53.Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Prefixes
variable {ν : Fin n → Prop} {χ : Fin n → Bool}
    {M N₀ H₀ t₀ b₀ : ℕ} {D₀ : Postorder.Split.Table}


open Nested.Cut
variable {lit : Mem Bool} {a₀ W : ℕ} {w₀ : Set (Fin n) → Prop}
open Pinnacle.Express Pinnacle.Express.Arc
variable {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)} {gate : Set (Fin n) → Prop}
theorem Match.site_old (m : Matches (menu a c π π σ) f d) (z : d.Site l α) : c.Site l α := by
  induction m with
  | empty | pair => exact False.elim z
  | cut h _ _ =>
    obtain ⟨rfl,rfl⟩ := z
    obtain ⟨k,u,e⟩ := h
    simp only [sub_self,add_zero] at e
    subst k
    exact u
  | merge _ _ h u => exact z.elim h u
  | rise _ h => exact h z

namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t


set_option maxHeartbeats 1700000 in
theorem margin {Z : ℕ}
    (y₀ : Finished a c e f π σ rows y v B)
    (a₁ : Charted n κ (rowBits n rows) y)
    (w : Wide n κ)
    (e₀ : leafPrice n y = π)
    (cost : Margin c κ Z) :
    Margin ζ (report n rows y).1 Z := by
  obtain ⟨_,_,g,_⟩ := t.transcript
  have b₀ := charted_raw g y₀.source y₀.last.levels
  have q₀ := Matching.raw_wide a₁ b₀ w
  obtain ⟨rows₂⟩ := Matching.raw_rows a₁ b₀
  have a₂ := g.kept
  rw [color_of y₀.source.size] at a₂
  have m := t.items
  rw [e₀] at m
  have r := t.served.shaved
  intro l α z
  have s := Match.site_old m (sites_back r.change z)
  obtain ⟨i,p,e⟩ := cost l α s
  refine ⟨i,p,?_⟩
  have x := Record.through (i:=i) rows₂
  have y₁ := Record.budget (i:=i) r.trace q₀
    (Needles.straight a₂ (ripened g.leaves) g.count).2
    (Needles.straight r.tape r.ripe r.length).2
  change (Z:ℤ) < l + allowance (Retie.next n (Observed.stack n y).1 (Observed.stack n y).2.2) i.val
  rw [Record.unchanged,← y₁,← x]
  exact e

end Docket
end NR15.Flag.Lobby

end
