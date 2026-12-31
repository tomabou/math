import NR53.WideLabChainMapped
import NR53.WideLabTrialColumn

/-! A recorded upper group contains either all axes of a virtual leaf or none of them. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {l₀ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

theorem same_site (v : Columns.Carries κ₁ o x₀) (w : x₀.Site l₀ α)
    (h : o ≤ k) (t : k < o+x₀.nodes) {i j : Fin m}
    (f : i ∈ α.zone) (g : j ∈ α.zone) :
    κ₁.zone k i ↔ κ₁.zone k j := by
  induction x₀ generalizing o with
  | real => exact False.elim w
  | cut =>
    rw [Upper.nodes] at t
    omega
  | merge c d a b =>
    obtain ⟨y,z,e⟩ := v.pieces
    rw [Upper.nodes] at t
    rcases lt_or_ge k (o+c.nodes) with k₀|k₀
    · rcases w with u|u
      · exact a y u h k₀
      exact iff_of_false (fun s => Set.disjoint_left.mp e (y.span.inside _ h k₀ i s) (u.zone f))
        (fun s => Set.disjoint_left.mp e (y.span.inside _ h k₀ j s) (u.zone g))
    rw [← Nat.add_assoc] at t
    rcases w with u|u
    · exact iff_of_false (fun s => Set.disjoint_left.mp e (u.zone f) (z.span.inside _ k₀ t i s))
        (fun s => Set.disjoint_left.mp e (u.zone g) (z.span.inside _ k₀ t j s))
    exact b z u k₀ t
  | rise a c z =>
    rw [Upper.nodes] at t
    obtain ⟨s,_,u⟩ := v.down
    rcases lt_or_eq_of_le (show k ≤ o+c.nodes by omega) with p|rfl
    · exact z s w h p
    exact (u i).trans ((iff_of_true (Upper.Site.zone (c:=c) w f) (Upper.Site.zone (c:=c) w g)).trans (u j).symm)

/-! Membership in a virtual cut is tracked by its single entrance axis. -/
section
open Branched
variable {χ₁ : Fin m → ℤ}

theorem hidden_adjacent (h : Adjacent μ o) (v : Pegged μ κ) (u : Monitors μ j₁)
    (p : Columns.Carries (orderTag m κ) 0 x₀) (d : κ.1 = x₀.nodes)
    (s : Synced e B D x₀ ρ π₁ χ₁) (l : ∀ g, B.axis g = e (j₁ g))
    {i : Fin m} (b : i ∈ x₀.hidden) :
    μ.mask o i.val = μ.mask (o+1) i.val := by
  obtain ⟨g,a⟩ := (s.hidden i).mp b
  obtain ⟨_,_,w,y⟩ := s.hit g
  have z (j) (t : j < μ.count) :
      μ.mask j i.val = μ.mask j (j₁ g).val := by
    rw [Strip.mask,v.flags]
    apply Bool.eq_iff_iff.mpr
    rw [v.count,d] at t
    exact same_site p w (Nat.zero_le _) (by simpa using t)
      ((y.zone _).mp a) ((y.zone _).mp ((l g) ▸ B.mem g))
  rw [z o (Nat.lt_of_succ_lt h.next),z _ h.next]
  exact h.mark (u g)

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
