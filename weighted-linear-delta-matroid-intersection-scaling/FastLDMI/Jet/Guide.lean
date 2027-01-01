import FastLDMI.Drift.Range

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


def through (u : Record V K) (i : V) (x : V → K) :=
  ¬u.higher i x ∧ x ⬝ᵥ u.vector i = 0

/-- Nonzero arm value on the annihilator of the closed prefix. -/
def active (u : Record V K) (i : V) := ∃ x, through u i x ∧ x i ≠ 0

structure Guide (s : Slots V) (B : Matrix V V K) (f : V → K) (h : V)
    (u : Record V K) (J : List V) : Prop where
  pivot : ∃ p ∈ J, f p ≠ 0
  hub : h ∈ J
  member : ∀ i, i ∉ J → s.hub i = h
  stable : ∀ i, i ∉ J → ∀ j, j ∉ J → (u.height i < u.height j ↔ s.height i < s.height j)
  pass : ∀ i, i ∉ J → ∀ x, ¬u.higher i x →
    ∀ y, s.hub y = h → s.height i < s.height y → quiet s B f y x
  cross : ∀ i, i ∉ J → ∀ x, through u i x → quiet s B f i x
  adjust : ∀ i, i ∉ J → ∀ x, ¬u.higher i x → ∃ c, through u i (Function.update x i c)

theorem earlier (o : u.height i ≤ u.height j) (a : ¬u.higher i x) :
    ¬u.higher j x := fun ⟨z,d,e,y⟩ => a ⟨z,d,o.trans_lt e,y⟩

namespace Guide
variable (r : Guide s B f h u J)
include r

theorem arm (z : i ∉ J) : i ≠ h := fun e => z (e.symm ▸ r.hub)

theorem monotone (z : i ∉ J) (t : j ∉ J) (b : s.height i ≤ s.height j) :
    u.height i ≤ u.height j :=
  le_of_not_gt fun v => not_lt.mpr b ((r.stable j t i z).mp v)

theorem wins (z : i ∉ J) (b : ¬u.higher j x) (v : s.hub y = h)
    (d : used s B f x y l) (o : s.height i < s.height y) : u.height i < u.height j := by
  by_contra! p
  exact r.pass i z _ (earlier p b) y v o _ d

include w
theorem finite (z : i ∉ J) : ∃ R, First (F s B h f) R := by
  obtain ⟨p,t,v⟩ := r.pivot
  exact first (exists_F (w:=w) i (r.member _ z) (r.arm z) v (fun a => z (a.symm ▸ t)))

theorem shift (z : i ∉ J) (b : ¬u.higher i x) :
    ∃ g, quiet s B f i g ∧ G s B h x = G s B h g := by
  obtain ⟨c,y⟩ := r.adjust i z x b
  exact ⟨_,r.cross i z _ y,funext fun l =>
    propext (Drift.update (w:=w) (r.member i z) (r.arm z) x c).symm⟩
end Guide


end
end FastLDMI.Jet
