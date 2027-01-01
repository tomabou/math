import FastLDMI.Jet.Guide

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}


structure Spot (s : Slots V) (B : Matrix V V K) (h : V) (f : V → K) (u : Record V K)
    (i : V) (R b c : ℕ) : Prop extends Level s B h f i R b c where
  live : ∃ g, G s B h g c ∧ through u i g

def apart (u : Record V K) (i j : V) := ∀ x, through u j x → x i = 0

include w z₁ r

theorem spot (z : i ∉ J) (d : active u i) :
    ∃ b c, Spot s B h f u i R b c := by
  obtain ⟨x,e,t⟩ := d
  obtain ⟨b,c,v,y⟩ := level_of_seed ⟨r.member _ z,r.cross i z _ e,t⟩ w z₁
  exact ⟨_,_,⟨v,x,y,e⟩⟩

namespace Spot
variable {v : Spot s B h f u i R b c} {v' : Spot s B h f u j R b' c'}
include v v'

theorem ordered (z : i ∉ J) (t : j ∉ J) (e : s.height j ≤ s.height i) :
    c ≤ c' ∧ b' ≤ b := by
  obtain ⟨x,a,g⟩ := v'.live
  have y := r.shift (w:=w) z (earlier (r.monotone t z e) g.1)
  obtain ⟨u',n,l⟩ := y
  rw [l] at a
  have := (v.toLevel.lower (w:=w) (z₁:=z₁) n a).1
  have := v.sum
  have := v'.sum
  omega

theorem rise (z : j ∉ J) (e : s.height j < s.height i) (o : apart u i j) :
    c < c' ∧ b' < b := by
  obtain ⟨x,a,g⟩ := v'.live
  have a' := r.pass j z _ g.1 _ v.member e
  have := v.toLevel.increase (w:=w) (z₁:=z₁) ⟨x,a,a',o x g⟩
  have := v.sum
  have := v'.sum
  omega
end Spot


end
end FastLDMI.Jet
