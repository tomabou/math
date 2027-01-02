import NR15.Flag.LeafOpen
import NR15.Flag.LeafPolicy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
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

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem policy (z : Spread X.file a e X.addr r)
    (l : Labels r r c) (g : c.full.Pairs (mates (Branched.layout e))) :
    AxisPolicyAt X.file X.file.count c.full τ := by
  rw [v.live.count,← Nat.zero_add c.nodes]
  refine z.policy v.live.face.tape l v.live.face.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i h; omega) v.live.face.fits ?_ (visible_label l g)
  rw [v.live.area]
  exact fun i b => (on_leg _).mp b


theorem advice (g : AxisPolicyAt X.file X.file.count c.full τ)
    (b : Restitch.Numbered X.file n base) (pivot : Bool) (t : ℕ) :
    FitsAt n X.start base pivot t := by
  intro i
  have pin : currentPin n X.start = f := (Phys.printed (z:=X.start) v.stack.root.data).1
  have piles_eq : piles n X.start = X.file.pile n X.file.count := funext v.live.tower
  have prices : evalAt n X.start.1.1.1.2 = τ := v.live.price
  rw [pin,piles_eq,prices]
  by_cases a : i ∈ realm e
  · have u : i ∈ c.zone := v.live.area.symm ▸ a
    have j := g i u
    have same : {k | c.full.together k i} = {k | f k = f i} := by
      ext k
      constructor
      · exact v.live.group k i
      intro b
      have y : f k = f i := b
      exact v.live.together _ ((v.live.here k).mpr (y.symm ▸ (v.live.here i).mp a)) _ a y
    rw [(v.live.live i).pin,same] at j
    obtain ⟨ρ,s,r⟩ := b.chosen
    exact j ρ s le_rfl base (fun i _ k _ => r i (Set.mem_univ _) k (Set.mem_univ _))
      τ _ (fun _ _ => rfl) (fun _ _ => Pile.Same.refl _) pivot t
  apply Advised.empty
  rw [v.live.external_pile (fun y => a ((v.live.here i).mpr y))]
  rfl

end Open

theorem Known.policy (v : Known X a e c r π τ w Q A₀ A)
    (m : Open (fill X a) U e c (completed r e) π τ Q A₀ A K f G)
    (g : c.full.Pairs (mates (Branched.layout e)))
    (q : Vote.Rated (fill X a).file n)
    (space : n ≤ 4*(massOf (Front.small n X.file.rows)+p+1)) (room : p ≤ n) :
    AxisPolicyAt (fill X a).file (fill X a).file.count c.full τ :=
  m.policy (m.spread v.sleep.agree v.keys q.fair.priority space room) (v.sleep.labels v.labels) g

end NR15.Flag.Glass

