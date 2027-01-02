import NR15.Flag.LobbySound
import NR15.Flag.GlassSlot
import NR15.Root.MdBallot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}


open NR53.Packing NR53.Skew.Hubs

open NR53.Front.Look
variable {base : Mem ℕ}
variable {U : Grid F}


open NR15.Flag.Stroke NR15.Flag.Glass.Tally NR53.Phys.Uncut

open NR15.Flag.Lobby
variable {sub : S ⊆ S₀} {M : ℕ}

theorem closed_labels (q : Refill.Labels r ρ c)
    (same : ∀ i ∈ c.zone, φ i = r i)
    (fibre : ∀ i ∈ c.zone, ∀ j, φ j = r i ↔ r j = r i) :
    Refill.Labels φ ρ c := by
  induction c with
  | real _ => exact new_pairs q same fibre
  | cut _ α =>
    intro j h
    refine ⟨(same _ h).trans (q j h).1,fun k => ?_⟩
    rw [same _ h,fibre j h]
    exact (q j h).2 k
  | merge _ _ a b =>
    exact ⟨a q.1 (fun _ m => same _ (.inl m)) (fun _ m => fibre _ (.inl m)),
      b q.2 (fun _ m => same _ (.inr m)) (fun _ m => fibre _ (.inr m))⟩
  | rise _ _ a => exact a q same fibre

theorem Open.laid (v : Open X U e c r π τ Q A₀ A K f G)
    (color : w = rowBits n X.pack.size) :
    Laid c X.pack.tape e r π (signs w) X.start := by
  refine ⟨Deck.anchor v.live,fun i _ => congrFun v.leaf i,?_,v.flat,
    fun i => slots_allowance (v.slots i),v.depth⟩
  rw [color]
  exact Restart.paint X.file X.addr X.mark n

namespace Known
variable (v : Known X a e c r π τ w Q A₀ A)
    (m : Open (fill X a) U e c (completed r e) π τ Q A₀ A K f G)
include v m

theorem origin (g : Space ((Branched.layout e).restrict sub) c)
    (u : Upper.Build true c ρ π τ (signs w) Q A₀)
    (q : Refill.Labels r ρ c) (same : c.uniform (signs w))
    (t : Margin c X.pack.tape M) :
    Lobby.Origin c X.pack.tape ((Branched.layout e).restrict sub) e (completed r e) ρ π (signs w) M := by
  refine ⟨m.stable,?_,m.live.area,
    closed_labels q (fun _ h => v.sleep.same h) (fun _ h => v.sleep.same_fibre h),u.separate,
    g,same,?_,⟨τ,Q,A₀,u⟩,t⟩
  · rw [m.live.area]
    exact fun _ h => m.live.stays _ h
  have b := m.live.face.leaves
  rw [m.prices] at b
  rw [v.color]
  exact b

theorem equipped (g : c.full.Pairs (mates (Branched.layout e)))
    (rated : Weave.Rated n X.pack.tape c.zone π)
    (room : n ≤ 4*(massOf (Front.small n X.file.rows)+p+1)) (pairs : p ≤ n) :
    Stroke.Armed n (topForm A A₀) (completed r e) (fill X a).launch (assigned (fill X a) U) := by
  have q : Vote.Rated (fill X a).file n := rated _ rfl (fun i _ => v.paid i)
  exact m.armed q (v.seed m g q room pairs) (v.policy m g q room pairs)

end Known
end NR15.Flag.Glass
