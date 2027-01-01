import FastLDMI.Tier.Track.Available

/-! # Small scopes contain only exposed ordinary leaves -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

theorem measure (v : ∀ i, c i ↔ i ∈ C) :
    Inventory.size c = C.card := by
  unfold Inventory.size
  congr 1
  ext i
  simp [v]

def Small (z : Route.Locus policy F) (α : Fin a) :=
  (F α).item.scope.card < policy.threshold

namespace Small
variable (b : Small z α)
include b

theorem card : Inventory.size (Rewrite.area z α) < policy.threshold := by
  rw [measure (Rewrite.area_scope z α)]
  exact b

theorem old : EmptyOn (z.stage (α.val+1)).bank (Rewrite.area z α) := by
  obtain ⟨_,_,h⟩ := z.valid (α.val+1)
  exact h.small b.card

theorem base (a₁ : Rewrite.area z α i) :
    ¬Rewrite.folded ((z.stage 0).nodes ((z.stage 0).m i)) := by
  have s : ∀ j, (z.stage 0).part ((z.stage 0).m i) j → Rewrite.area z α j := by
    intro j e
    have h : (z.stage α.val).m j = (z.stage α.val).m i := by
      generalize t : α.val = m
      have d : m ≤ a := by rw [← t]; exact α.isLt.le
      clear t
      induction m with
      | zero => exact e
      | succ m ih => exact (z.step ⟨m,d⟩).finer (ih (Nat.le_of_succ_le d))
    exact (Rewrite.next_closed z α h).mpr a₁
  exact ordinary z.bottom (z.fixed _ _) (lt_of_le_of_lt (Inventory.size_mono s) b.card)

theorem pick (a : Rewrite.area z α i) :
    i ∈ Rewrite.physical (z.stage 0) D ↔ i ∈ D := by
  rw [Rewrite.mem_physical]
  exact and_iff_left (b.base a)

theorem chosen (s : Arbor.Span (Rewrite.area z α) ρ) (D : Finset V) :
    pull ρ (Rewrite.physical (z.stage 0) D) = pull ρ D :=
  Rewrite.same_pull s (fun _ i => b.pick i)

theorem clear [DecidableEq K] (g : Rewrite.Choice (z.stage 0) D θ)
    (r : Axis V) (B : Matrix V V K) :
    EmptyOn (Rewrite.bin r (z.stage 0) θ B) (Rewrite.area z α) :=
  fun i k => (Flux.owner r B g i).mpr (b.base k)

theorem free : (F α).frame = none := by
  have m := b.old _ (show Rewrite.area z α (F α).item.hub from
    ((z.step α).scope _).mp (z.step α).good.hub)
  have t (s : Traverse.Entry V K) (x y : Traverse.State V K)
      (d : Route.Step policy x s y) (h : y.bank.owner s.item.hub = none) : s.frame = none := by
    cases d with
    | @openAt _ g w j l r e =>
      cases e.disk with
      | ordinary => rfl
      | packet a u =>
        have v := u _ e.fixed
        change y.bank.owner g = none at h
        rw [h] at v; contradiction
  exact t _ _ _ (z.step α) m

theorem rise (a : i ∈ (F α).item.scope) :
    (z.stage (α.val+1)).q i =
      grow (z.stage α.val).q (F α).item.hub (F α).item.len i := by
  have g := z.step α
  have d (s : Traverse.Entry V K) (x y : Traverse.State V K)
      (t : Route.Step policy x s y) (p : s.frame = none)
      (u : i ∈ s.item.scope) : y.q i = grow x.q s.item.hub s.item.len i := by
    have h := (t.scope i).mp u
    rw [grow,(t.inside u).2]
    cases t with
    | @openAt _ g w j l r e =>
      obtain ⟨_,_,v⟩ := e.valid.stored e.fixed
      cases e.disk.link v with
      | packet => contradiction
      | ordinary y => exact y.prices i h
  exact d _ _ _ g b.free a

end Small


end
end FastLDMI.Tier.Track
