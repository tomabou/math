import NR15.Flag.LowInvoice
import NR15.Flag.LowCounts
import NR15.Flag.LaxInvoice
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
    {N H lo : ℕ} {lit : Mem Bool}
    {x : Tableau F} {ρ ψ : Fin n → Fin n}



open NR15.Flag.Lax


namespace Rows
variable (u : Rows n κ η)
include u

theorem select_ticket (t : ∀ k < κ.1, lengthAt (A₁) k = lengthAt (A₂) (u.f k))
    (j : ∀ k < κ.1, beginAt (A₁) k = beginAt (A₂) (u.f k))
    (p : Tidy.LowInvoice n κ ν W N H lo lit) :
    Tidy.LowInvoice n η ν W N H lo lit := by
  obtain ⟨Z,u₁,u₂⟩ := p.amount
  refine ⟨Z,u₁,fun cut w low => ?_⟩
  let g := cut ∘ u.f
  have r : Touches (A₁) g {i | i ∈ Z} := by
    intro k h i
    obtain ⟨l,b,c⟩ := w _ (u.forward h) i
    exact ⟨l,b,(Set.ext_iff.mp (u.enter k h).zone _).mpr c⟩
  have a (k) (h : k < κ.1) : linked (A₂) cut (u.f k) → linked (A₁) g k := by
    rintro (y|⟨l,e,d⟩)
    · exact Or.inl y
    obtain ⟨_,_,_,b,_⟩ := id e
    refine Or.inr ⟨_,u.edge h e,?_⟩
    simp only [g,Function.comp_apply,t _ h,d,u.right _ b]
  have h₀ (k) (h : k < κ.1) (x : g k ≠ none) : ¬Slice.heavy n κ lit (sort N H lo) k := by
    have v := low _ (u.forward h) x
    unfold Slice.heavy at v ⊢
    rw [(u.enter k h).zone]
    exact v
  refine le_trans ?_ (u₂ g r h₀)
  have e := u.sums (v:=fun i => Height.tally (A₂) cut (u.f i))
    (w:=Height.tally (A₂) cut) (fun _ _ => rfl)
  rw [← e]
  apply sum_le_sum
  intro k h
  have b := mem_range.mp h
  simp only [Height.tally,← j _ b,← t _ b]
  change _ ≤ meet (cut (u.f k)) _ _ - _
  by_cases q : linked (A₂) cut (u.f k)
  · rw [ite_eq_left q,ite_eq_left (a k b q)]
  rw [ite_eq_right q]
  split <;> omega


end Rows
theorem retie_select (u : Tidy.LowInvoice n κ ν W N H lo lit) (fees : Mem ℤ) :
    Tidy.LowInvoice n (Retie.next n κ fees) ν W N H lo lit := by
  let y := Retie.next n κ fees
  have h (k : ℕ) (a : k < κ.1) (i : Fin n) :
      (orderTag n y).zone k i ↔ (A₁).zone k i := by
    change (y.2.1.2 k).2.2.2.2 i.val = true ↔ _
    rw [show (y.2.1.2 k).2.2 = _ from retie_eq (n:=n) a fees]
    rfl
  obtain ⟨Z,e,b⟩ := u.amount
  refine ⟨Z,e,fun cut v low => ?_⟩
  have w : Touches (A₁) cut {i | i ∈ Z} := by
    intro k s d
    obtain ⟨j,x,p⟩ := v k s d
    exact ⟨j,x,(h k s j).mp p⟩
  have h₀ (k) (t : k < κ.1) (x : cut k ≠ none) : ¬Slice.heavy n κ lit (sort N H lo) k := by
    have v : ¬Slice.heavy n y lit (sort N H lo) k := low _ t x
    have s : Old.area n y k = Old.area n κ k := Set.ext (h _ t)
    unfold Slice.heavy at v
    rw [s] at v
    exact v
  refine le_trans ?_ (b cut w h₀)
  change ∑ k ∈ range κ.1, Height.tally (orderTag n y) cut k ≤ _
  apply sum_le_sum
  intro k m
  have j := mem_range.mp m
  have q : linked (orderTag n y) cut k → linked (A₁) cut k := by
    rintro (e|⟨l,⟨i,r,t,u,g,d⟩,o⟩)
    · exact Or.inl e
    refine Or.inr ⟨l,⟨i,(h _ j i).mp r,t,u,(h _ u i).mp g,?_⟩,?_⟩
    · exact fun a s z b => d _ s z ((h _ (z.trans u) i).mpr b)
    change lower (cut k) (y.2.1.2 k).2.2.2.1 = _ at o
    rw [show (y.2.1.2 k).2.2 = _ from retie_eq (n:=n) j fees] at o
    exact o
  have e : beginAt (orderTag n y) k = beginAt (A₁) k :=
    congrArg Prod.fst (retie_eq (n:=n) j fees)
  have d : lengthAt (orderTag n y) k = lengthAt (A₁) k :=
    congrArg (fun t => t.2.1) (retie_eq (n:=n) j fees)
  rw [Height.tally,Height.tally,e,d]
  by_cases r : linked (orderTag n y) cut k
  · rw [ite_eq_left r,ite_eq_left (q r)]
  rw [ite_eq_right r]
  split <;> omega


theorem raw_select {δ' : Bool} {γ' : Upper (Fin n)} {P' : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {s : Fin n → ℤ}
    (u : Rows n κ η)
    (old : Upper.Kept (A₁).Known δ 0 γ f π p (signs χ) P A₀)
    (v : Upper.Kept (A₂).Known δ' 0 γ' ψ π q s P' E)
    (a : κ.1 = γ.nodes) (b : η.1 = γ'.nodes) (r : Ripe γ)
    (h : Tidy.LowInvoice n κ ν W N H lo lit) : Tidy.LowInvoice n η ν W N H lo lit ∧ Consistent (A₂) := by
  have x (k) (z : k < η.1) : Law n (replica n π η) k :=
    NR15.Root.Labels.laws (x:=replica n π η) v.taped (by intro i w;omega)
      (fun i _ => by symm; exact dite_eq_left i.isLt) (Nat.zero_le _) (by rwa [zero_add,← b])
  have t (k) (h : k < κ.1) : lengthAt (A₁) k = lengthAt (A₂) (u.f k) := by
    have j := (Needles.straight old r a).2 k h
    have p := (u.enter k h).time
    change (κ.2.1.2 k).2.2.2.1 = (η.2.1.2 (u.f k)).2.2.2.1
    omega
  exact ⟨u.select_ticket t (u.synchronized t (fun _ => verdict old a) x) h,anchored x⟩


theorem fold_select (v : Trace n κ η) (w : Wide n κ) (c : Consistent (A₁))
    (h : Tidy.LowInvoice n κ ν W N H lo lit) : Tidy.LowInvoice n η ν W N H lo lit := by
  obtain ⟨xs,u,s⟩ := folded v w
  obtain ⟨Z,y,p⟩ := h.amount
  let S := fun J : Set (Fin n) =>
    (∃ i ∈ Z, i ∈ J) ∧ ¬big (sort N H lo) (fun i : Fin n => lit i.val) J
  have b : Selective.Agrees (A₁) S (W:ℤ) :=
    fun cut z => p cut (fun k e f => (z k e f).1) (fun k e f => (z k e f).2)
  have z := b.fold c u.2 u.1 s.2 s.1
  exact ⟨Z,y,fun cut g t => z cut (fun k e f => ⟨g k e f,t k e f⟩)⟩

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
