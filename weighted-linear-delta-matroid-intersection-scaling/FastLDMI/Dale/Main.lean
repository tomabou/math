import FastLDMI.Dale.Arrange

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}

variable [DecidableEq K]


def compute (w₀ : Axis U) (d : Axis V) (C : Context U V K) (f : V → K) (q : V → V)
    (p : V) (r : List V) (k : ℕ) := do
  let P ← prepare d C p r f
  useAll w₀ d C q p r k P

def fee (k : ℕ) := rate k + 56000

include x

theorem provided (w₀ : Axis U) (d : Axis V) :
    Provided C (full univ f p) (compute w₀ d C f q p r k)
      (fee k) (d.len+1) (301*(r.length+1)) (10*(d.len+1)) := by
  obtain ⟨⟨b,y⟩,m⟩ := prepared (x:=x) d
  obtain ⟨m₁,m₂⟩ := x.limits d y
  obtain ⟨L,v,t⟩ := (x.run w₀ d y).mono le_rfl le_rfl m₁ m₂
  refine ⟨L,v.mono (by unfold fee;omega) le_rfl le_rfl le_rfl,?_⟩
  simp only [compute,Pulse.bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right m _) t).trans ?_
  unfold fee;ring_nf;omega


end
end FastLDMI.Dale
