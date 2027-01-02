import NR15.Flag.LobbyHeld
import NR15.Flag.GlassMount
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


open NR53.Repair.Actual.Middle.Veil NR53.Repair.Actual.Middle.Veil.Release

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem pinned : currentPin n X.start = f := (Phys.printed (z:=X.start) v.stack.root.data).1

theorem slot (i : Fin n) :
    Slots X.pack.tape i.val (piles n X.start i) (currentPin n X.start i).val (r i).val := by
  rw [v.pinned]
  exact v.slots i

theorem charted (raw : Slice.Raw n w X.pack.tape D p₀) :
    Charted n X.pack.tape w X.start :=
  Lobby.chart raw (Middle.Proper.known v.stack.root.data) v.slot

theorem closed (o : Origin c X.pack.tape ((Branched.layout e).restrict sub) e r ρ π (signs w) M)
    (color : w = rowBits n X.pack.size) :
    Lobby.Last ((Branched.layout e).restrict sub) c e r π (signs w) X.start := by
  have z := v.laid color
  obtain ⟨_,_,_,d⟩ := o.build
  have q : Lobby.Room c r π (leafPrice n X.start) := by
    rw [v.leaf]
    intro l α h i _
    simpa using Lobby.positive d h
  refine ⟨z.anchor,?_,z.paint,?_,z.depth,?_⟩
  · rw [v.leaf]
    exact fun _ _ _ => rfl
  · intro i k
    rw [z.flat i k]
    rfl
  rw [← o.area]
  exact serves o.separate o.labels o.space.pairs o.colors o.even q

theorem still (o : Origin c X.pack.tape ((Branched.layout e).restrict sub) e r ρ π (signs w) M)
    (color : w = rowBits n X.pack.size)
    (u : Layered n X.start)
    (len : X.pack.tape.1 ≤ 10*n) :
    Finished ((Branched.layout e).restrict sub) c e r π (signs w) X.pack.size X.start U
      (topForm A A₀) := by
  have z := v.closed o color
  have l := v.board.stage v.stack v.depth z.anchor o.fixed
  have k := initial_usage (Middle.Proper.known v.stack.root.data) v.slot len
  refine ⟨z,tier_source l v.size u v.sums,k.walk (.stop v.stack rfl),
    ⟨o.fixed,_,_,l,v.inverse⟩,?_⟩
  rw [o.area]
  exact ⟨z.serves,v.stack.root.data.length,by
    rw [v.pinned];exact fun i => (v.live.here i).symm,z.flat⟩

end Open
end NR15.Flag.Glass
