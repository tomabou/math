import NR15.Flag.RotorFrame

/-! Terminal conditions for the finite traversal. Price order
and stable heavy order are the only cross-stage constraints. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

variable {x y : Reel F} {z : Params} {G : Grid F}


def sequence (x : Frame F) :=
  ∀ m (f : ℕ → ℕ), (∀ i < m, Script.marked x.1 (f i)) →
    (∀ i j, i < j → j < m → Script.ahead x.1 (f i) (f j) ∨ f i = f j) →
    Lane.ordered x.2.1.1 m (x.2.1.2.1 ∘ f)

structure Sound (x : Reel F) (r : ℕ) : Prop where
  bounded : Compact (actions x) r
  prices : ∀ t, t+1 < x.1 → ∀ i j,
    Script.marked (x.2 t).1 i → Script.marked (x.2 t).1 j →
    Script.marked (x.2 (t+1)).1 i → Script.marked (x.2 (t+1)).1 j →
    rate (x.2 t) i ≤ rate (x.2 t) j → rate (x.2 (t+1)) i ≤ rate (x.2 (t+1)) j
  ordered : ∀ t < x.1, sequence (x.2 t)
  cost : ∑ t ∈ range x.1, Query.charge (x.2 t).2.2 ≤ (r:ℝ)

namespace Sound
variable (s : Sound x r) (p : Set.InjOn z.1.2 (range z.1.1))

def position (s : Sound x r) := s.bounded.toPreserves.place

include s
theorem pinned_at (u : Journal.live (book x z) i t) :
    pinned (x.2 t).1 i (s.position t i) :=
  s.bounded.toPreserves.located (X:=trial x z) u

theorem followed (v : t < x.1) (w : i < (Script.list (x.2 t).1).1) :
    s.position t ((Script.list (x.2 t).1).2 i) = i := by
  have c : pinned (x.2 t).1 ((Script.list (x.2 t).1).2 i) i := ⟨w,rfl⟩
  exact (s.bounded.marked t v).one
    (s.pinned_at (z:=((0,fun _ => 0),0,0)) (live.mpr ⟨v,(s.bounded.marked t v).active c⟩)) c

theorem ranked (u : Journal.live (book x z) i t) (v : Journal.live (book x z) j t)
    (q : s.position t i ≤ s.position t j) : Script.ahead (x.2 t).1 i j ∨ i = j := by
  have a := s.pinned_at u
  have b := s.pinned_at v
  rcases lt_or_eq_of_le q with h|h
  · exact Or.inl ⟨_,_,a,b,h⟩
  exact Or.inr (a.2.symm.trans ((congrArg _ h).trans b.2))

include p in
def census (s : Sound x r) (p : Set.InjOn z.1.2 (range z.1.1)) :
    Journal.Census (book x z) where
  single := (s.bounded.toPreserves.census (X:=trial x z) p).single
  locate i t h := by
    rw [Rotor.listed (live.mp h).1]
    exact ⟨s.position t i,s.pinned_at h⟩
  pro := p
  rank := s.position
  sorted t h i j d e := by
    rw [Rotor.listed h] at e ⊢
    rw [s.followed h (d.trans_lt e),s.followed h e]
    exact d
  priority t i j a b c d q := by
    rcases s.ranked a b q with w|rfl
    · exact ((s.bounded.marked _ (live.mp c).1).follows (s.pinned_at c) (s.pinned_at d)
        (s.bounded.rank _ (live.mp c).1 _ _ (live.mp c).2 (live.mp d).2 w)).le
    exact le_rfl
  prices t i j a b c d := by
    rw [grade (live.mp a).1,grade (live.mp b).1,grade (live.mp c).1,grade (live.mp d).1]
    exact s.prices _ (live.mp c).1 _ _
      (live.mp a).2 (live.mp b).2 (live.mp c).2 (live.mp d).2
  runs t m f a b := by
    by_cases q : m = 0
    · intro i g; omega
    have w := (live.mp (a 0 (by omega))).1
    have eq : Journal.key (book x z) t = (x.2 t).2.1.2.1 := by
      funext i
      rw [Journal.key,recorded w]
    rw [eq,recorded w]
    exact s.ordered _ w m f
      (fun _ h => (live.mp (a _ h)).2)
      (fun i j l u => s.ranked (a _ (l.trans u)) (a _ u) (b i j l.le u))

end Sound
end NR15.Flag.Rotor

