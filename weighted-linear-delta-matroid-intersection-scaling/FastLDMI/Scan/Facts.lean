import FastLDMI.Star.Base

/-!
# What the first-contact scan needs from the true response space

A valid direction is only ever tested by a scalar contact. The scan
will not be given any of the relations, spaces, or tests below.
-/

open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Scan

structure Data (V K : Type) [Field K] where
  hub : V → V
  B : Star.Square V K
  c : V → K

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {i j k : V} {u v : V → K}

structure Proper (D : Data V K) : Prop where
  fix : ∀ i, D.hub (D.hub i) = D.hub i
  alt : Alt D.B

structure Model (D : Data V K) where
  near : V → V → Prop
  hot : V → Prop
  good : (V → K) → Prop

namespace Model
variable (M : Model D)

def Within (i : V) (v : V → K) := ∀ j, v j ≠ 0 → M.near i j
def External (i : V) (r : V → K) :=
  r = D.c ∨ ∃ v, M.good v ∧ (∀ j, M.near i j → v j = 0) ∧ r = D.B *ᵥ v

structure Facts : Prop where
  prop : Proper D
  symm : ∀ {i j}, M.near i j → M.near j i
  trans : ∀ {i j k}, M.near i j → M.near j k → M.near i k
  star : ∀ {i j}, D.hub i = D.hub j → M.near i j
  heat : ∀ {i j}, M.near i j → M.hot i → M.hot j
  cold : ∀ {i j}, M.near i j → ¬M.hot i → D.hub i = D.hub j
  freeze : ∀ {i r}, ¬M.hot i → M.External i r → r (D.hub i) = 0
  pin : ∀ {i r}, ¬M.hot i → M.External i r → r i ≠ 0 →
      M.good (Star.unitVec K (D.hub i))
  active : ∀ {i r v}, M.hot i → M.External i r → r i ≠ 0 → M.Within i v →
      (M.good v ↔ r ⬝ᵥ v = 0)

namespace Facts
variable {M} (h : Facts M)
include h

theorem within (g : M.near i j) (v : M.Within i u) : M.Within j u :=
  fun _ e => h.trans (h.symm g) (v _ e)

theorem reflex (i : V) : M.near i i := h.star rfl

theorem to_hub (i : V) : M.near i (D.hub i) := h.star (h.prop.fix _).symm

theorem external (g : M.near i j) (x : M.External i u) : M.External j u := by
  rcases x with rfl | ⟨v,hv,out,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨v,hv,fun k e => out k (h.trans g e),rfl⟩

theorem unit (g : M.near i j) : M.Within i (Star.unitVec K j) := by
  intro k e
  by_cases r : j = k
  · rwa [← r]
  · exact (e (by rw [Star.delta,if_neg r])).elim

end Facts
end Model
end FastLDMI.Scan
