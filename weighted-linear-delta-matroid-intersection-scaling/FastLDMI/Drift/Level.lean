import FastLDMI.Drift.First

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}


structure Level (s : Slots V) (B : Matrix V V K) (h : V) (f : V → K) (i : V)
    (R b c : ℕ) : Prop where
  member : s.hub i = h
  left : First (P s B h f i) b
  right : ∃ g, Seed s B h f i g ∧ G s B h g c
  sum : b+c = R

theorem level_of_seed (d : Seed s B h f i g) (w : Heavy.Problem s B f h q a)
    (z₁ : First (F s B h f) R) :
    ∃ b c, Level s B h f i R b c ∧ G s B h g c := by
  obtain ⟨b,c,u,v,z⟩ := orders (w:=w) (z₁:=z₁) d
  exact ⟨_,_,⟨d.member,u,⟨_,d,v.hit⟩,z⟩,v.hit⟩

namespace Level
variable {m₀ : Level s B h f i R b c}
include w z₁ m₀

theorem lower (u : quiet s B f i g) (v : G s B h g l) :
    c ≤ l ∧ (l = c → g i ≠ 0) := by
  have a := bounded (w:=w) (z₁:=z₁) m₀.member u m₀.left.hit v
  have := m₀.sum
  exact ⟨by omega,fun j => a.2 (by omega)⟩

theorem last (x : b = 0) : q i = a := by
  subst b
  exact w.row i ((P_zero (w:=w) _).mp m₀.left.hit)

theorem first (x : c = 0) : q i = q h := by
  obtain ⟨u,y,t⟩ := m₀.right
  let v := shade q (q i) u
  have e : Seed s B h f i v := ⟨y.member,
    fun l n => y.silent l (light (w:=w) (q i) n),by simpa [v,shade] using y.awake⟩
  obtain ⟨b',c',a,d,k⟩ := orders (w:=w) (z₁:=z₁) e
  have h₀ := m₀.left.least a.hit
  have h₁ := m₀.sum
  rw [show c' = 0 by omega] at d
  have f := (G_zero (w:=w) _).mp d.hit
  exact Eq.symm (by_contra fun m => f (if_neg m))

end Level


end
end FastLDMI.Drift
