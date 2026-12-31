import NR53.DelayedZone

/-! One new timestamp suffices. A witness that a dormant protected axis can use an allowed alternative is monotone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}

theorem Fresh.more (f : Fresh L σ n) (c : ¬L.used i) :
    Fresh (L.add i x) (Function.update σ i n) (n+1) := by
  refine ⟨f.1.trans (Nat.lt_succ_self _),?_⟩
  rintro j (rfl|u)
  · rw [Function.update_self];exact Nat.lt_succ_self _
  · rw [stay c u];exact (f.2 _ u).trans (Nat.lt_succ_self _)

theorem Valid.live (d : Valid D R M L σ A P) (u : ∀ k, (M k).live → (N k).live) :
    Valid D R N L σ A P :=
  fun i h p v => d i h p (mt (u _) v)

theorem Valid.more (d : Valid D R M L σ A P) (c : ¬L.used i) :
    Valid D R M (L.add i x) (Function.update σ i n) A P := by
  intro j h p v
  obtain ⟨l,e,m,y,t,z,u,b⟩ := d j h p v
  exact ⟨l,e,m,y,t,z,u.more c,b⟩

theorem wake_mono (c : ¬(M (R.ofAxis i)).live) (k : H) (v : (M k).live) :
    (wake R M i t x k).live := by rwa [wake_live c v]

theorem wake_permits (c : ¬(M (R.ofAxis i)).live) (v : R.permits M j) :
    R.permits (wake R M i t x) j := by
  simp only [permits,wake_live c v.1]
  exact v

theorem finish_live (k : H) (v : (M k).live) (m : (M a).live) :
    (finish R M L i a k).live := by
  unfold finish
  split
  · rw [merge];split
    · exact m
    · exact v
  · exact v

/-! Every legal step preserves the hypotheses of the scan. Once a part is live it stays live, and every earlier candidate remains permitted. -/
section
variable {u v w : Desk F H I} {r : ℕ}

namespace Good
variable (b : Good E A P u)
include b

theorem follow (d : Move R A P u v) : Good E A P v := by
  cases d with
  | wake h g c q =>
    exact ⟨b.frame.woken c q,b.zone.woken b.hubs h g,b.fresh,b.valid.live (wake_mono c),b.hubs⟩
  | rise _ p _ s y t =>
    have l := b.frame.pull_fuse p s y t
    exact ⟨b.frame.merged l,b.zone.merged l,b.fresh,b.valid.live (fun k => (l.live k).mpr),b.hubs⟩
  | issue h p c s r =>
    have m := (b.frame.partner p s c b.fresh r.1).1
    exact ⟨b.frame.commit p s c b.fresh r,b.zone.committed b.frame h p s c b.fresh r,
      b.fresh.more c,(b.valid.more c).live (fun k l => finish_live k l m),b.hubs⟩

theorem live (d : Move R A P u v) (k : H) (e : (u.M k).live) : (v.M k).live := by
  cases d with
  | wake _ _ c _ => exact wake_mono c k e
  | rise _ p _ s y t => exact ((b.frame.pull_fuse p s y t).live k).mpr e
  | issue _ p c s r => exact finish_live k e (b.frame.partner p s c b.fresh r.1).1

theorem permits (d : Move R A P u v) (j : I) (e : R.permits u.M j) : R.permits v.M j := by
  cases d with
  | wake _ _ c _ => exact wake_permits c e
  | rise _ p _ s y t => exact (b.frame.pull_fuse p s y t).retains e
  | issue _ p c s r =>
    simp only [Desk.addAt,finish]
    split
    next h => exact (b.frame.finish_fuse p s c b.fresh r h).retains e
    · exact e

theorem quiet (h : u.Done R A) : Quiet R u.M u.L A :=
  b.frame.quiet b.zone.inside h.1 (fun _ a _ => b.zone.hub _ a)
    fun _ t l n y a => by_contra fun g => h.2 _ t l ⟨n,y,a,g⟩

end Good

theorem Move.used (d : Move R A P u v) (j : I) (e : u.L.used j) : v.L.used j := by
  cases d with
  | wake => exact e
  | rise => exact e
  | issue => exact Or.inr e

end

end Delayed

end NR53.Skew.Hubs
