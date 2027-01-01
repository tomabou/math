import FastLDMI.Jet.Interior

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
variable {e : Line s q u M.special D} {g₀ : M.bands = publish s h q a 0 D}
    {j' : M.height = u.height} {r' : Guide s B f h u M.special}
include e g₀ j' r'

theorem intervals (H : 4 ≤ γ) (l : ∀ i, i ∉ M.special → M.price i = q i) :
    Intervals s q M γ := by
  constructor
  · rw [g₀]
    intro x y i o b
    obtain ⟨P,z,T,y',rfl⟩ := place y
    have m := e.good z (by rw [y'];simp)
    rw [(item_fields _ _ _ _ _ _).2.2] at b
    have m' := m.scope i o b
    rw [item_hit]
    split
    · exact m'.2.2
    exact ⟨m'.1,m'.2.1⟩
  · rw [g₀]
    intro x y
    obtain ⟨P,z,T,y',rfl⟩ := place y
    rw [(item_fields _ _ _ _ _ _).1]
    refine ⟨(size_ok _).2.1.trans (le_trans ?_ e.length),(size_ok _).2.2.2⟩
    rw [y',List.length_append,List.length_cons]
    omega
  · rw [g₀]
    exact fun _ => buckets.trans (Nat.mul_le_mul_right _ H)
  · rw [g₀]
    exact fun _ _ => (depth e).trans (by omega)
  · exact l
  · rw [j'];exact r'.stable

include w
theorem flow (k : V) : Flow k s B f h q a u M := by
  constructor
  · intro i o j _ d t x y l _ v z a m
    rw [j']
    exact r'.wins o l a (l:=d.card-1) ⟨d,z,t,y,le_rfl⟩ m
  intro i o j _ d t x y l _ v z a L b n
  obtain ⟨x',g',k',d'⟩ := b
  rw [g₀] at g'
  obtain ⟨P,z',T,y',rfl⟩ := place g'
  rw [Nat.zero_add] at d' k'
  rw [(item_fields _ _ _ _ _ _).1] at k'
  rw [j',←k']
  rw [y'] at e
  exact e.interior (w:=w) (r:=r') o d' l a (l:=d.card-1) ⟨d,z,t,y,le_rfl⟩ (by rwa [k'])
end Line


end
end FastLDMI.Jet
