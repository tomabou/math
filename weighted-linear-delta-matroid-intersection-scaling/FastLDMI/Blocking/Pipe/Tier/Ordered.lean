import FastLDMI.Blocking.Pipe.Tier.Prefix

/-! Only hubs of height three or more are clipped. The two first physical levels cover the extra level-zero dummy of an ordered star. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J L P : Finset (Fin N)}

namespace Tips

variable (a : Compressed.Shape s H)
include a

theorem height (h : Heavy s H x) : 1 < s.track.level x := by
  rw [level a]
  have := h.2
  omega

theorem previous (h : Heavy s H x) (f : s.track.follows x y) :
    s.height x = s.height y + 1 := by
  have e := f.2
  rw [level a,level a] at e
  have := h.2
  omega

theorem prior_unique (h : Heavy s H x) (f : s.track.follows x y) (p : s.track.follows x z) :
    y = z := by
  have g : s.hub x = s.hub y := f.1
  exact a.chain y z (g ▸ h.1) (f.same p).1
    (Nat.succ.inj ((previous a h f).symm.trans (previous a h p)))

theorem after_unique (h : Heavy s H x) (r : Heavy s H y)
    (f : s.track.follows x z) (p : s.track.follows y z) : x = y :=
  a.chain x y h.1 (f.next p).1 ((previous a h f).trans (previous a r p).symm)

theorem singleton (h : Heavy s H x) (f : s.track.follows x y)
    (i : Axes T (Axes T I)) :
    rearrange s B (Track.hub x) i = if i=Track.endpt y then 1 else 0 := by
  have m := Nat.zero_lt_of_lt (height a h)
  rw [rearrange,Track.wire,if_pos (Track.high_hub.mpr m)]
  rcases i with t | (z | z)
  · simp [Track.arrow,Track.hub,Track.endpt]
  · simp [Track.arrow,Track.hub,Track.endpt]
  have v : s.track.follows x z ↔ z = y := ⟨fun l => prior_unique a h l f,by rintro rfl;exact f⟩
  simp [Track.hub,Track.endpt,Track.arrow,v]

end Tips

end
end FastLDMI.Blocking.Tree.Tier
