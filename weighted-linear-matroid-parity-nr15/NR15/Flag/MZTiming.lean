import NR15.Flag.MZLayout
import NR15.Flag.MZAccess
import NR15.Blank.Passage
import NR15.Tier.CxStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open Wedge.Spin.Crop
variable {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

theorem cut_next (g : UpperFrame e.toEmbedding c ξ) (i : c.Site l₀ α) :
    ∃ β, ξ.Site l₀ β ∧ Frame e.toEmbedding α β := by
  induction g with
  | real => exact i.elim
  | cut _ g =>
    obtain ⟨rfl,rfl⟩ := i
    exact ⟨_,⟨rfl,rfl⟩,g⟩
  | merge _ _ a b =>
    rcases i with i|i
    · obtain ⟨β,u,f⟩ := a i
      exact ⟨β,.inl u,f⟩
    · obtain ⟨β,u,f⟩ := b i
      exact ⟨β,.inr u,f⟩
  | rise _ _ a => exact a i

theorem hidden_eq (g : UpperFrame e.toEmbedding c ξ) (i : Fin n) :
    i ∈ ξ.hidden ↔ e i ∈ c.hidden := by
  induction g with
  | real => rfl
  | cut _ g => exact g.mem
  | merge _ _ a b => exact or_congr a b
  | rise _ _ a => exact a

namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem charged_eq (u : k < κ.1) :
    charged N H b (χ ∘ e) (e ⁻¹' Z) (Old.area n η k) ((χ ∘ e) (Old.pin n η k)) ↔
      charged N H b χ Z (Old.area n κ k) (χ (Old.pin n κ k)) := by
  rw [charged_marked,charged_marked,w.marked u]
  refine or_congr Iff.rfl (not_congr ?_)
  rw [Set.disjoint_left,Set.disjoint_left]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact fun a => h ((w.zone u j).mpr a)
  exact fun h i a => h ((w.zone u i).mp a)

open Pinnacle.Express
theorem charged_total (N H b : ℕ) (Z : Set (Fin n)) (i : Fin n) :
    amount n η (χ ∘ e) (charged N H b (χ ∘ e) (e ⁻¹' Z)) i =
      amount n κ χ (charged N H b χ Z) (e i) := by
  unfold Pinnacle.Express.amount
  rw [w.count]
  refine sum_congr rfl ?_
  intro k a
  have x : (η.2.1.2 k).2.2.2.1 = (κ.2.1.2 k).2.2.2.1 := w.slots.time _ (mem_range.mp a)
  exact if_congr (and_congr (w.zone (mem_range.mp a) i) (w.charged_eq (mem_range.mp a)))
    (congrArg Int.toNat x) rfl


theorem passage (N H a : ℕ) (ρ : Fin n → Fin n)
    (g : UpperFrame e.toEmbedding c ξ) (s : c.Separate) (r₁ : ξ.Separate) :
    NR15.Flag.Lobby.Passage N H a e c ρ κ χ ξ (turn e ρ) η (χ ∘ e) 0 0 := by
  have t {α β : Spin.Structure (Fin n)} (u : Frame e.toEmbedding α β) (i : Fin n) :
      Weave.sizeAt N H (χ ∘ e) β.zone (turn e ρ i) =
        Weave.sizeAt N H χ α.zone (ρ (e i)) := by
    have m (i : Fin n) : i ∈ β.zone ↔ e i ∈ α.zone := u.mem
    rw [Weave.sizeAt_eq (a:=a),Weave.sizeAt_eq (a:=a),mass_equal m]
    simp [Branched.signs,turn]
  refine ⟨hidden_eq g,?_,?_,?_⟩
  · intro h β y
    obtain ⟨α,u,f⟩ := cut_back g y
    exact ⟨h,α,u,Set.ext (fun _ => f.mem),fun i _ => ⟨by simp [w.allowance],t f i⟩⟩
  · intro i _
    simp [w.allowance]
  intro x _ i
  have v := w.charged_total N H x ∅ i
  rw [Set.preimage_empty] at v
  unfold dues NR15.Flag.Lobby.ledger
  rw [v,add_zero]
  by_cases y : i ∈ ξ.hidden
  · obtain ⟨l,β,u,h⟩ := NR15.Flag.Lobby.source y
    obtain ⟨α,q,f⟩ := cut_back g u
    have r : e i ∈ α.zone := f.mem.mp h
    rw [added_at r₁ u h,added_at s q r]
    have b : charged N H x (χ ∘ e) ∅ β.zone ((χ ∘ e) (turn e ρ i)) ↔
        charged N H x χ ∅ α.zone (χ (ρ (e i))) := by
      unfold NR15.Flag.Lobby.charged
      rw [score_at,score_at,t f i]
      simp
    simp only [b,le_refl]
  rw [added_clear y,added_clear (mt (hidden_eq g i).mpr y)]

end Trace

end NR15.Flag.Macro.Migrate
