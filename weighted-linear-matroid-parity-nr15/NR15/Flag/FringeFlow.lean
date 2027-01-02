import NR15.Flag.Fringe

/-! Single-color extensions preserve every existing activation, add no
new dark activations and never reintroduce a discarded name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

namespace Fringe
variable {x : Packet} {u : Bool} {p q : ℤ} {a b k l : ℕ} {r : Mem ℤ}

variable {y : Input} {g : Script.Act F}

theorem post (t : located (old y) u i j) :
    located (finish y) u i (size y+j) := by
  refine ⟨Nat.add_lt_add_left t.1 _,?_,(right t.1).1.trans t.2.2⟩
  rw [wanted,(right t.1).2.1]
  exact t.2.1

theorem split (t : located (finish y) u i j) :
    (u = false ∧ j < size y ∧ base y+j = i) ∨
    ∃ p, j = size y+p ∧ located (old y) u i p := by
  obtain ⟨m,h,e⟩ := t
  change j < size y+Bundle.count (old y) at m
  by_cases a : j < size y
  · rw [wanted,(left a).2.1] at h
    exact .inl ⟨h.resolve_right (by decide),a,(left a).1.symm.trans e⟩
  have r : j-size y < Bundle.count (old y) := by omega
  have c : j = size y+(j-size y) := by omega
  rw [c,wanted,(right r).2.1] at h
  rw [c,(right r).1] at e
  exact .inr ⟨_,c,r,h,e⟩

theorem flow (v : Flow x (old y) u n g) (h : n ≤ base y) :
    Flow x (finish y) u n g := by
  refine ⟨v.listed,v.before,?_,?_,v.enter,?_⟩
  · intro i t
    obtain ⟨m,k⟩ := v.after i t
    obtain ⟨j,u⟩ := mem_pool.mp m
    exact ⟨mem_pool.mpr ⟨_,post u⟩,k⟩
  · intro i m k
    obtain ⟨j,u⟩ := mem_pool.mp m
    rcases split u with ⟨_,_,rfl⟩ | ⟨_,_,g⟩
    · omega
    exact v.retain _ (mem_pool.mpr ⟨_,g⟩) k
  intro i j t
  obtain ⟨_,_,a,b,m⟩ := v.exit i j t
  exact ⟨_,_,post a,post b,Nat.add_lt_add_left m _⟩

def additions (y : Input) (u : Bool) := if u then 0 else size y

theorem charge (v : Charge (old y) u n g k) :
    Charge (finish y) u n g (k+additions y u) := by
  refine ⟨?_,v.changes.trans (Nat.le_add_right _ _),v.effort.trans (Nat.cast_le.mpr
    (Nat.le_add_right _ _))⟩
  have s : fresh (finish y) u n ⊆ fresh (old y) u n ∪
      (range (additions y u)).image (base y+·) := by
    intro i m
    obtain ⟨p,q⟩ := mem_filter.mp m
    obtain ⟨j,t⟩ := mem_pool.mp p
    rcases split t with ⟨rfl,h,r⟩ | ⟨j,_,q₁⟩
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr h,r⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_pool.mpr ⟨_,q₁⟩,q⟩)
  exact ((card_le_card s).trans (card_union_le _ _)).trans
    (Nat.add_le_add v.made (card_image_le.trans (card_range _).le))

end Fringe
end NR15.Flag.Ordered.Bundle

