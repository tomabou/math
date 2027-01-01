import FastLDMI.Jet.Issue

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


theorem Line.sources (w : Problem s B f h q a) (r : Guide s B f h u J)
    (g : Line s q u J D) : D.length ≤ side s h := by
  cases D using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton P z =>
    have y := g.good z (by simp)
    obtain ⟨m,b⟩ := r.finite (w:=w) y.start
    obtain ⟨b',c,v⟩ := spot (w:=w) (z₁:=b) (r:=r) y.start y.left
    have := g.left (w:=w) (z₁:=b) (r:=r) v
    have := v.sum
    have : m ≤ (other s h).card := by
      obtain ⟨d,p,_,t⟩ := b.hit
      exact b.least ⟨d,p,card_le_card p,t⟩
    change _ ≤ (other s h).card+1
    rw [List.length_append,List.length_singleton];omega


end
end FastLDMI.Jet
