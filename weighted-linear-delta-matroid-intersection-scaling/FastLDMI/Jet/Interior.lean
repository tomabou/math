import FastLDMI.Jet.Limits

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

variable {z z' : Rod V K} {P T D : List (Rod V K)}


namespace Line
variable (e : Line s q u J (P ++ z :: T))
include w r e

theorem interior (o : i ∉ J)
    (t : (item s h q a z (min P.length T.length)).hit s q i)
    (b : ¬u.higher j x) (p : s.hub y = h) (d : used s B f x y l)
    (u₀ : l < size (min P.length T.length)) :
    size (min P.length T.length) = 1 ∧ (q i = q h ∨ q i = a) ∨
      s.height y ≤ s.height i ∧ u.height i < u.height j := by
  have v := e.good z (by simp)
  rw [item_hit] at t
  split at t
  · next ee =>
    exact Or.inl ⟨by rw [ee.1,size_zero],by rw [t];exact ee.2⟩
  next ee =>
    obtain ⟨R,g⟩ := r.finite (w:=w) o
    obtain ⟨b₁,c₁,x₁⟩ := spot (w:=w) (z₁:=g) (r:=r) v.start v.left
    obtain ⟨b₂,c₂,x₂⟩ := spot (w:=w) (z₁:=g) (r:=r) v.stop v.right
    have pre : Line s q u J (P ++ [z]) :=
      e.sub (List.Sublist.append (.refl _) (List.singleton_sublist.mpr (by simp)))
    have post := e.sub (List.sublist_append_right P (z::T))
    have l₁ := pre.left (w:=w) (z₁:=g) (r:=r) x₁
    have l₂ := post.right (w:=w) (z₁:=g) (r:=r) x₂
    have x₀ := (size_ok (min P.length T.length)).2.1
    have d₁ : l < c₁ := by
      by_contra! m
      exact ee ⟨by omega,.inl (x₁.toLevel.first (w:=w) (z₁:=g) (by omega))⟩
    have d₂ : l < b₂ := by
      by_contra! m
      exact ee ⟨by omega,.inr (v.price.trans (x₂.toLevel.last (w:=w) (z₁:=g) (by omega)))⟩
    refine .inr ⟨?_,?_⟩
    · by_contra! f'
      obtain ⟨x',a',j'⟩ := x₂.live
      have := r.pass z.stop v.stop x' j'.1 y p (t.1.trans_lt f')
      exact not_le.mpr d₂ (x₂.toLevel.behind (w:=w) (z₁:=g) p d ⟨x',a',this⟩)
    by_contra! f'
    have := r.shift (w:=w) v.start (earlier (f'.trans (r.monotone o v.start t.2)) b)
    exact not_le.mpr d₁ (x₁.toLevel.ahead (w:=w) (z₁:=g) p d this)
end Line


end
end FastLDMI.Jet
