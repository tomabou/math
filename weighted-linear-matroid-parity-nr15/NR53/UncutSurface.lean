import NR53.UncutSignals

/-! Visibility at every batch boundary, including the empty prefix and the final step. The live array is allowed to contain pending updates and constant-factor padding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

theorem Chain.boundary (d : Chain J R z P t Q l k₀ fee) (y : Stacked R z P)
    (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∀ i ≤ k₀, Picture v₁ (values Q f (widthAt z.1.1.1.1.1.2 n i)) →
      Held.Stored v₁ b₀ → z.1.1.1.1.1.2+1 ≤ v₁.1.1 → n+1 ≤ v₁.1.2 →
      Scope.Drawn b₀ (hopBack^[i] z).1.1 v₁ := by
  induction d generalizing v₀ f C M with
  | done =>
    intro i a
    obtain rfl := Nat.eq_zero_of_le_zero a
    rw [widthAt,zero_mul,values_zero]
    exact drawn y q g
  | @step _ _ _ _ _ z _ t _ _ _ _ e _ ih =>
    rintro (_|i) a p
    · rw [widthAt,zero_mul,values_zero] at p
      exact drawn y q g p
    have m : widthAt z.1.1.1.1.1.2 n (i+1) = e.size + widthAt z.1.1.1.1.1.2 n i := by
      rw [width_succ,add_comm,e.length];rfl
    rw [m,second_values] at p
    rw [Function.iterate_succ_apply]
    obtain ⟨_,_,u,⟨M',c⟩,h,_⟩ := J.correct (t:=t) e.seen q g e.cut e.source e.known e.order x
    exact ih e.seen.next u c h i (by omega) p

namespace Timeline

structure Exposed (a : Track F) : Prop extends a.Sound where
  shown : ∀ i ≤ a.stops, Scope.Drawn a.capacity (hopBack^[i] a.start).1.1 (a.frame i)

theorem expose {ρ : Mem ℕ} (d : Chain J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P) (o : Ordered n z)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    Exposed (track z n K₀ N₀ s₀ k₀ Q f ρ) := by
  have a := sound (ρ:=ρ) d x y o q g
  refine ⟨a,?_⟩
  intro i h
  have u := Track.cut_le h
  have r := (a.valid.preserve u).2
  rw [fetch_values] at r
  simp only [Track.history,Mass.replay,metered_values,track] at r
  apply d.boundary y (x.start (f:=f)) q g i h r (a.valid.stored u)
  · rw [live_dim]
    change z.1.1.1.1.1.2 + 1 ≤ K₀
    have := x.rows;omega
  rw [live_dim];exact x.cols

end Timeline

end Uncut

end NR53.Phys
