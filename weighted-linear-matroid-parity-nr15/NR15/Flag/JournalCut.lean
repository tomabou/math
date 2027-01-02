import NR15.Flag.JournalRank

/-! The partition into retirement blocks is an analysis object only. For
each block there may be two uncharged positions (at the boundary). The
other positions form an interval on which the paths of actual witnesses
give the progress estimates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

structure Accounts (x : Book F) (S : Finset D) where
  first : D → ℕ
  last : D → ℕ
  low : D → ℕ
  high : D → ℕ
  use : D → ℕ → ℕ
  cover : ∀ t < depth x, ∃ d ∈ S, t = first d ∨ t = last d ∨ low d ≤ t ∧ t < high d
  path : ∀ d ∈ S, ∀ i a b, low d ≤ a → a+b ≤ high d → liveSpan x i a b →
    ∃ y : ℕ → Marks.Spot, ∀ j < b,
      Visible (record x (a+j)).1 (key x (a+j) i) (y j) (y (j+1)) (use d (a+j))

namespace Accounts
variable {x : Book F} (v : Accounts x S)

def start (o : ℕ) (d : D) := max o (v.low d)
def length (o w : ℕ) (d : D) := min (o+w) (v.high d) - v.start o d
def index (o : ℕ) (d : D) (j : ℕ) := v.start o d - o + j
def mass (t : ℕ) := ∑ d ∈ S, v.use d t
def total (o w : ℕ) := ∑ t ∈ range w, v.mass (o+t)

theorem loc (d : D) (o j : ℕ) : o + v.index o d j = v.start o d + j := by
  unfold index start; omega
theorem bound (d : D) (e : j < v.length o w d) : v.index o d j < w := by
  unfold index
  unfold length at e
  unfold start at *
  omega

theorem covers (g : o+w ≤ depth x) (u : t < w) :
    ∃ d ∈ S, t = v.first d - o ∨ t = v.last d - o ∨
      ∃ j < v.length o w d, v.index o d j = t := by
  obtain ⟨d,p,r⟩ := v.cover (o+t) (by omega)
  refine ⟨d,p,?_⟩
  rcases r with r|r|r
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  exact Or.inr (Or.inr ⟨o+t-v.start o d,by unfold length start; omega,by unfold index start; omega⟩)

theorem sequence {d : D} (p : d ∈ S) (g : liveSpan x i o w) :
    ∃ y : ℕ → Marks.Spot, ∀ j < v.length o w d,
      Visible (record x (o+v.index o d j)).1 (key x (o+v.index o d j) i)
        (y j) (y (j+1)) (v.use d (o+v.index o d j)) := by
  by_cases e : v.length o w d = 0
  · exact ⟨fun _ => ⟨False,0,0,0⟩,fun _ b => False.elim (by omega)⟩
  have a : v.start o d + v.length o w d ≤ v.high d := by unfold length at *; omega
  have h : liveSpan x i (v.start o d) (v.length o w d) := by
    intro j e
    rw [← v.loc]
    exact g _ (v.bound _ e)
  obtain ⟨y,u⟩ := v.path _ p _ _ _ (le_max_right ..) a h
  refine ⟨y,?_⟩
  intro j b
  rw [v.loc]
  exact u j b

def restrict (u : Census x) (p : 0 < w) (g : w*k+w ≤ depth x) :
    Replay.Cover (input (x,w,k)) S where
  same := Replay.same _
  single := Journal.single u (show w*k < depth x by omega) rfl
  order _ := Journal.order u
  price _ := Replay.prices (coherent u w k)
  size := v.length (w*k) w
  first d := v.first d - w*k
  last d := v.last d - w*k
  slot := v.index (w*k)
  use d j := v.use d (w*k+v.index (w*k) d j)
  cover _ := v.covers g
  valid d _ _ := v.bound d
  path i b d m := by
    obtain ⟨y,h⟩ := v.sequence m (surviving (listed (z:=(x,w,k)) b))
    refine ⟨y,fun j a => ?_⟩
    change Visible (stage (tray (x,w,k)) (v.index (w*k) d j)).1
      (arm (tray (x,w,k)) (v.index (w*k) d j) i) _ _ _
    rw [recorded (v.bound d a),aimed (v.bound d a)]
    exact h _ a

end Accounts
end NR15.Flag.Journal
