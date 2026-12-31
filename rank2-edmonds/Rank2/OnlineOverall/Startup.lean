import Rank2.OnlineOverall.Equipment
import Rank2.OnlineMeso.Contract
import Rank2.OnlineSchedule.Fees

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlineOverall
open Polynomial Online Forest Forest.Epoch OnlineAssets OnlineSchedule
open OnlinePhase (Evaluation)
variable {n p m b k q c t a d l L u v z : ℕ} {f : Rates}
    {H : Hardware} {β γ α ε η D : ℝ} {s : Bool}

abbrev Layout := ∀ (m n p : ℕ), n ≤ 4*width m → p ≤ 4*width m → Design m n p

abbrev ShortPlaced (j : Layout) (h : Hardware) (L : ℕ) :=
  ∀ m n p hn hp, Placed h true (1/2) 0 1 L (j m n p hn hp)

namespace Equipment
variable (r : Equipment l c t a b q)

noncomputable def short (j : Layout) : OnlineMeso.Short := by
  classical
  exact fun d n p m =>
    if hs : Stage.Size d n p m l then
      OnlinePhase.phase (r.plans d m p hs.2.1 hs.2.2) (j m n p hs.1 hs.2.1)
    else .seq .snd .fst

theorem short_eq (j : Layout) (hs : Stage.Size d n p m l) :
    r.short j d n p m =
    OnlinePhase.phase (r.plans d m p hs.2.1 hs.2.2) (j m n p hs.1 hs.2.1) := by
  simp only [short,dite_eq_left hs]

theorem small_columns {m p : ℕ} (hp : p = 1 ∨ p = 2) : p ≤ 4*width m := by
  unfold width;omega

noncomputable def serve (j : Layout) : OnlineLocal.StationRun.Family := by
  classical
  exact fun d m p =>
    if h : l*width m^2 ≤ d ∧ (p=1 ∨ p=2) then
      let hp := small_columns (m:=m) h.2
      OnlinePhase.step (r.plans d m p hp h.1) (j m 0 p (Nat.zero_le _) hp)
    else fun _ _ Y k => .seq (.pair .fst (.seq .snd .snd)) (k Y)

theorem serve_eq (j : Layout) (hd : l*width m^2 ≤ d) (hp : p=1 ∨ p=2) :
    r.serve j d m p = OnlinePhase.step (r.plans d m p (small_columns hp) hd)
      (j m 0 p (Nat.zero_le _) (small_columns hp)) := by
  simp only [serve,dite_eq_left (And.intro hd hp)]

def smallPair : Guard (ℝ × ℝ) := Guard.wrap (1/2,0)

theorem pair_eq : smallPair.spec = ((1:ℝ)/2,0) := Guard.spec_wrap _

def fixed : Pair smallPair.spec.1 smallPair.spec.2 := by
  rw [pair_eq]
  exact OnlineSchedule.small

@[noinline,nospecialize] def shortRun (h : Hardware) (j : Guard Layout)
    (v : ShortPlaced j.spec h L) : OnlineMeso.ShortEC (r.short j.spec) l (q+1) := by
  intro d n p m hs
  rw [r.short_eq j.spec hs,← Guard.spec_wrap (j.spec m n p hs.1 hs.2.1)]
  exact r.numerics smallPair h true fixed (Guard.wrap _) hs 1
    (L:=L) (by rw [Guard.spec_wrap,pair_eq];exact v ..)

@[noinline,nospecialize] def serveRun (h : Hardware) (j : Guard Layout)
    (v : ShortPlaced j.spec h L) : OnlineLocal.StationRun.Equipped (r.serve j.spec) l (q+1) := by
  intro d m p hd _ hp
  rw [r.serve_eq j.spec hd hp,← Guard.spec_wrap (j.spec m 0 p (Nat.zero_le _) (small_columns hp))]
  exact r.station smallPair h true fixed (Guard.wrap _) (small_columns hp) hd
    (L:=L) (by rw [Guard.spec_wrap,pair_eq];exact v ..)

end Equipment

end Rank2.OnlineOverall
