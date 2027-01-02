import NR15.Flag.PanelRun

/-! A single system of marks for an interval of persistent targets
accounts for all order scales and the pivot and price passes. It is
chosen after the retirement blocks become known. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}

variable {D : Type*} {S : Finset D} {x : Input F}


structure Cover (x : Input F) (S : Finset D) where
  same : Same x
  single : Set.InjOn x.1.1.1.2 (range (rows x.1))
  order : ∀ t < len x.1, Lane.ordered (stage x.1 t).1 (rows x.1) (arm x.1 t)
  price : ∀ t < len x.1, Lane.rising (stage x.1 t).1 x.2.1.1 (arm (priced x 1) t)
  size : D → ℕ
  first : D → ℕ
  last : D → ℕ
  slot : D → ℕ → ℕ
  use : D → ℕ → ℕ
  cover : ∀ t < len x.1, ∃ d ∈ S, t = first d ∨ t = last d ∨ ∃ j < size d, slot d j = t
  valid : ∀ d ∈ S, ∀ j < size d, slot d j < len x.1
  path : ∀ i < rows x.1, ∀ d ∈ S, ∃ w : ℕ → Marks.Spot,
    ∀ j < size d, Visible (stage x.1 (slot d j)).1 (arm x.1 (slot d j) i)
      (w j) (w (j+1)) (use d j)

structure Shape (x : Input F) (n : ℕ) : Prop where
  xPos : 0 < cols x.1
  yPos : 0 < rows x.1
  xLe : cols x.1 ≤ n
  yLe : rows x.1 ≤ n
  pos : 0 < cap x.1
  thin : min (cols x.1) (rows x.1) ≤ cap x.1 * cap x.1
  height : 6 * len x.1 ≤ cap x.1

namespace Cover
variable (u : Cover x S)

def marks (d : D) := ∑ i ∈ range (u.size d), u.use d i

include u
theorem back (a : i < x.2.1.1) : ∃ j < rows x.1, x.1.1.1.2 j = x.2.1.2 i := by
  let e := fun j : Fin (rows x.1) =>
    (⟨x.2.2 j.val,(u.same.inside _ j.isLt).trans_eq u.same.equal⟩ : Fin (rows x.1))
  have h : Function.Injective e := by
    intro j k b
    have t : x.2.2 j.val = x.2.2 k.val := congrArg Fin.val b
    exact Fin.ext (u.single (mem_range.mpr j.isLt) (mem_range.mpr k.isLt)
      ((u.same.align _ j.isLt).symm.trans ((congrArg x.2.1.2 t).trans (u.same.align _ k.isLt))))
  obtain ⟨j,p⟩ := Finite.surjective_of_injective h ⟨i,a.trans_eq u.same.equal⟩
  exact ⟨_,j.isLt,(u.same.align _ j.isLt).symm.trans (congrArg x.2.1.2 (congrArg Fin.val p))⟩

def linear (m : 0 < L) : Route (ordered x L) S where
  len := u.size
  first := u.first
  last := u.last
  slot := u.slot
  use := u.use
  unit := m
  scale h := False.elim (h rfl)
  cover := u.cover
  valid := u.valid
  path := u.path

def fees (k : ℕ) : Route (priced x k) S where
  len := u.size
  first := u.first
  last := u.last
  slot := u.slot
  use := u.use
  unit := one_pos
  scale _ := rfl
  cover := u.cover
  valid := u.valid
  path i a d b := by
    obtain ⟨j,p,h⟩ := u.back a
    obtain ⟨w,g⟩ := u.path j p d b
    refine ⟨w,fun t r => ?_⟩
    have eq : arm (priced x k) (u.slot d t) i = arm x.1 (u.slot d t) j :=
      congrArg (stage x.1 (u.slot d t)).2.1 h.symm
    rw [eq]
    exact g t r

theorem permit [DecidableEq D] (h : Shape x n) (b : S.card ≤ c)
    (g : ∑ d ∈ S, u.marks d ≤ p) : Valid x n c p := by
  refine ⟨u.same,fun L t => ?_,fun k d => ?_⟩
  · apply Permit.of_route (u.linear t) h.xPos h.yPos h.xLe h.yLe h.pos h.thin h.height
      _ b g
    intro t m
    exact ⟨fun _ => u.order t m,fun q => False.elim (q rfl)⟩
  have y : rows (priced x k) = rows x.1 := u.same.equal
  apply Permit.of_route (u.fees k) h.xPos (y.symm ▸ h.yPos) h.xLe
    (y.symm ▸ h.yLe) h.pos _ h.height _ b g
  · rw [y]
    exact h.thin
  intro t m
  exact ⟨fun q => False.elim (d q),fun _ => u.price t m⟩

end Cover
end NR15.Flag.Replay
