import FastLDMI.Blocking.Pipe.Series.Arrived

/-! A new arrival restores all cursor ceilings by transitivity of the backward relation. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
include s g

theorem admitted (a : Numeric.Rates x C d) (e : 0 < x.base) :
    z₀.Admitted x a.shape (current z₀) := by
  let h : Ready m₀ a.shape c₀ := g
  have g₀ := s.eligible h
  have q := screen_price (a:=z₀.lens) a e g₀.global (g₀.shallow a)
  have v := g₀.good a
  refine ⟨g₀,?_,s.paint h⟩
  rw [s.pages]
  rcases g.recorded with r|⟨V',W',w,P,S,R,p,t,r,y,b⟩
  · rw [r,Screen.ReadyFor]
    change (z₀.screen x a.shape).Cover _ _ _
      (Screen.reload (standard a.shape) d.successes _ (blank d))
    rw [blank_reload]
    exact Screen.blank_cover q v
  let u : Screen.Change w P S R (z₀.screen x a.shape) z₀.avail z₀.sources (current z₀)
      z₀.ids.toFinset := by
    refine ⟨p,t,?_⟩
    intro j m n
    obtain ⟨f,h'⟩ := s.converse h j m n
    obtain ⟨l,z⟩ := b j f
    refine ⟨l,?_⟩
    intro i d₀ j₀
    obtain ⟨i',a₀,k₀,v₀⟩ := h' i d₀ j₀
    obtain ⟨i'',a₁,k₁,v₁⟩ := z i' a₀ v₀
    exact ⟨i'',a₁,k₀.trans k₁,v₁⟩
  exact u.restore r y v q

theorem period (a : Numeric.Rates x C d) (e : 0 < x.base) :
    ∃ y, z₀.Period x a.shape y ∧ ∃ out, z₀.Certified x a.shape C (current z₀) y out :=
  BandInput.period_spec a e (s.admitted g a e)

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
