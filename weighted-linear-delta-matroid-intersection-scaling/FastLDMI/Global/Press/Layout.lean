import FastLDMI.Global.Feed.Action
import FastLDMI.Global.Finder.Issued
import FastLDMI.Pulse.Index

/-! # Placement of one live row and its optionally retained version -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}

/-- The pairs indexed by special slots have separate archive addresses.
Every map is a stored address array. -/
structure Layout (V U : Type) where
  live : V → U
  localAt : U → V
  archive : V → U

structure Placed (D : Layout V U) (m : Heavy.Machine V K) : Prop where
  left : Function.LeftInverse D.localAt D.live
  disjoint : ∀ i ∈ m.special, ∀ j, D.archive i ≠ D.live j
  unique : ∀ i ∈ m.special, ∀ j ∈ m.special, D.archive i = D.archive j → i = j

namespace Layout

variable (D : Layout V U) (m : Heavy.Machine V K)

def liveSet := univ.filter (fun r => D.live (D.localAt r) = r)
def saved := m.special.map D.archive
def keys := m.special.flatMap (fun i => [D.live i,D.archive i])

theorem in_keys : r ∈ D.keys m ↔
    ∃ i ∈ m.special, r = D.live i ∨ r = D.archive i := by simp [keys]

theorem length : (D.keys m).length = 2*m.special.length := by
  unfold keys
  induction m.special with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,
      List.length_nil]; omega

end Layout

variable {D : Layout V U} (d : Placed D m)
namespace Placed
include d

theorem live (i : V) : D.live i ∈ D.liveSet := by simp [Layout.liveSet,d.left i]

theorem live_key : D.live i ∈ D.keys m ↔ i ∈ m.special := by
  rw [Layout.in_keys]
  constructor
  · rintro ⟨j,p,h|h⟩
    · exact d.left.injective h ▸ p
    exact (d.disjoint j p i h.symm).elim
  exact fun p => ⟨i,p,.inl rfl⟩

theorem archived (c : i ∈ m.special) : D.archive i ∈ D.keys m :=
  (D.in_keys m).mpr ⟨i,c,.inr rfl⟩

theorem inactive (c : i ∈ m.special) : D.archive i ∉ D.liveSet :=
  fun h => d.disjoint i c _ (mem_filter.mp h).2.symm

end Placed

end
end FastLDMI.Global.Press
