import FastLDMI.Jet.Spot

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


structure Rod (V K : Type) where
  start : V
  stop : V
  key : ℕ
  coeff : V → K

variable {z z' : Rod V K} {P T D : List (Rod V K)}

structure Good (s : Slots V) (q : V → ℤ) (u : Record V K) (J : List V)
    (z : Rod V K) : Prop where
  start : z.start ∉ J
  stop : z.stop ∉ J
  order : s.height z.stop ≤ s.height z.start
  left : active u z.start
  right : active u z.stop
  price : q z.start = q z.stop
  scope : ∀ i, i ∉ J → z.coeff i ≠ 0 →
    s.height z.stop ≤ s.height i ∧ s.height i ≤ s.height z.start ∧ q i = q z.start

def prior (s : Slots V) (u : Record V K) (z z' : Rod V K) :=
  s.height z'.start < s.height z.stop ∧ apart u z.stop z'.start

structure Line (s : Slots V) (q : V → ℤ) (u : Record V K) (J : List V)
    (D : List (Rod V K)) : Prop where
  good : ∀ z ∈ D, Good s q u J z
  order : D.Pairwise (prior s u)

namespace Line
variable (e : Line s q u J D)
include e

theorem sub (g : P.Sublist D) : Line s q u J P :=
  ⟨fun _ v => e.good _ (g.subset v),e.order.sublist g⟩

theorem length : D.length ≤ Fintype.card V := by
  have g : (D.map Rod.start).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ e.order
    intro x y d j a b
    change x.start = y.start at b
    exact (not_lt.mpr (e.good _ d).order) (b.symm ▸ (show s.height y.start < s.height x.stop from a.1))
  simpa using (List.toFinset_card_of_nodup g).symm.trans_le (card_le_univ _)

end Line


end
end FastLDMI.Jet
