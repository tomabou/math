import FastLDMI.Blocking.Pipe.Series.Passing

/-! An empty arrival readies the exact cursor archive at the new aperture, without charging any fresh columns. -/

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

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

def saved (p : BandInput.Prepared d D K) : State d K :=
  ⟨p.cache,p.pages,p.ordinary,p.color⟩

theorem after_entry (a : Numeric.Rates x C d) (p : 0 < x.base)
    (k : z₀.Admitted x a.shape L₀) (l : z₀.ids = [])
    (u : Cold z₀.cache a.shape (z₀.avail \ z₀.sources) F₀) :
    Ready (saved (z₀.enter x a.shape).value) a.shape
      ⟨frame z₀ L₀,z₀.avail,F₀⟩ := by
  have y := k.fresh_spec a
  have r := (k.activation a p).2.1
  rw [k.entered a p]
  refine ⟨rfl,rfl,⟨k.guide,k.hue⟩,k.reach,.inr ⟨V,W,z₀.screen x a.shape,
    z₀.avail,z₀.sources,L₀,rfl,rfl,r,k.good a,?_⟩,y.2.1,?_,?_⟩
  · exact fun j m => ⟨m,fun i h e => ⟨i,h,le_rfl,e⟩⟩
  · intro j m i h o
    have e : j ∉ z₀.ids := by simp [l]
    exact (y.2.2.2 j i).trans ((if_neg e).trans (k.kept j m e i h o))
  intro j m i h o
  have e : j ∉ z₀.ids := by simp [l]
  exact (y.2.2.2 j i).trans ((if_neg e).trans (u j m i h o))

theorem vault_entry (a : Numeric.Rates x C d) (p : 0 < x.base)
    (k : z₀.Admitted x a.shape L₀) :
    Wall.capital C d.capacity d.globalRank (saved (z₀.enter x a.shape).value).cache =
      Wall.capital C d.capacity d.globalRank z₀.cache := by
  rw [k.entered a p]
  simp only [saved,initial,Wall.capital,(k.fresh_spec a).1]

end Archive

end
end FastLDMI.Blocking.Tree
