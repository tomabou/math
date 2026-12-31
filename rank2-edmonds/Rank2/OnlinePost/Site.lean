import Rank2.OnlinePost.Arrange

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

abbrev slots (t : ℕ) := 16*t+1024
abbrev actor (c t : ℕ) := c+64*t+131072
abbrev stage (c t : ℕ) := 64*c+1024*t+1048576

namespace Files
variable (v : Trip e) (z : Blueprint f j c t)
    (he : s.delay+e.size ≤ j.block) (x : Files r c a)

/-- Delay services for the current fresh parcel. -/
@[macro_inline] def desk (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    Activation.Desk (r.task f j he) c (slots t) := by
  let o := device v z he
  refine ⟨x.old.grid.up ?_,x.old.probe.up ?_,x.live.up ?_,?_,?_⟩
  · unfold slots;omega
  · unfold slots;omega
  · unfold slots;omega
  · exact ⟨fun i => (x.bundle.seq (o.base.slot i)).up (by unfold slots;omega),
      by unfold slots;omega⟩
  · unfold slots;omega

@[macro_inline] def display (ha : a ≤ 64) :
    Display (r.task f j he).depot c (slots t) where
  atMask _ _ h :=
    (x.bundle.seq ((device v z he).display.access h)).up (by unfold slots;omega)

variable {w₀ : Code A (Expansion.Columns m p)}

@[macro_inline] def switched (y : EC w₀ c a) (ha : a ≤ 64) (hc : 131072+64*t ≤ c) :
    UniformForest.Reader ((r.task f j he).switch w₀) c (slots t) where
  room := by unfold slots;omega
  slot key := by
    let o := (desk v z he x ha hc).base
    rcases key with ⟨i,j⟩|⟨i,j | (_|_)⟩|u
    · exact o.slot (.core i j)
    · exact o.slot (.terminal i (.inl j))
    · exact (((y.seq EC.snd).atIdx i (by omega)).atIdx () (by omega)).up (Nat.zero_le _)
    · exact o.slot (.terminal i (.inr true))
    · exact o.slot (.frozen u)
end Files

end Rank2.OnlinePost
