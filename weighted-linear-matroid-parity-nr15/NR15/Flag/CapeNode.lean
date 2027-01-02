import NR15.Flag.RidgeIndex
import NR15.Flag.AuxKeep
/-! Work down an unchanged branch, using only the numerical log
of the surviving nodes. The local distance from the leaves is
invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def spot (x : Cabinet F) (i : Fin n) (d : ℕ) : Node n := (Level.head x i d,d)
def alive (x : Cabinet F) (u : Log) (i : Fin n) (d : ℕ) :=
  d < Level.extent x i.val ∧ keeps u (spot x i d)

def link (x y : Cabinet F) (u : Log) (σ : Fin n → Fin m) (i : Fin n) (d e : ℕ) :=
  alive x u i d ∧ e + Level.extent x i.val = d + Level.extent y (σ i).val

theorem spot_eq (p : Level.Sound n x) (v : i ∈ Level.cell x d j) :
    spot x i d = (j,d) := Prod.ext (Fin.ext ((Level.head_eq p v.1).trans v.2)) rfl

theorem members (p : Level.Sound n x) (v : d < Level.extent x i.val) :
    i ∈ region x (spot x i d) ∧ IndexStack.wide (Level.head x i d)
      (Level.cell x d (Level.head x i d)) := by
  obtain ⟨s,w⟩ := (Level.big_iff p).mp ((Level.extent_iff p).mp v)
  rw [Level.area p s] at w
  exact ⟨Set.mem_toFinset.mpr (Level.location p s),w⟩

theorem vicinity (p : Level.Sound n x) (v : i ∈ Level.cell x d j)
    (w : IndexStack.wide j (Level.cell x d j)) : d < Level.extent x i.val := by
  rw [Level.extent_iff p,Level.big_iff p,Level.area p v.1]
  exact ⟨v.1,by rw [show Level.head x i d = j from congrArg Prod.fst (spot_eq p v)];exact w⟩

include p₀ g₀

theorem alive.node (b : alive x u i d) : spot x i d ∈ nodes n x :=
  mem_nodes.mpr ⟨g₀ d (Nat.zero_le _) _ (members p₀ b.1).2,(members p₀ b.1).2⟩

theorem alive.survives (b : alive x u i d) (w : j ∈ region x (spot x i d)) :
    Aux.survives x u j := ⟨_,b.node p₀ g₀,b.2,w⟩

theorem alive.here (b : alive x u i d) : Aux.survives x u i :=
  b.survives p₀ g₀ (members p₀ b.1).1

theorem alive.pivot (b : alive x u i d) : Aux.survives x u (Level.head x i d) :=
  b.survives p₀ g₀ (Set.mem_toFinset.mpr (resident p₀ (members p₀ b.1).2))

include a
theorem alive.next (b : alive x u i d) (t : d ≤ f) (v : f < Level.extent x i.val) :
    alive x u i f := by
  rcases lt_or_eq_of_le t with t|rfl
  · have l := members p₀ v
    have s := members p₀ b.1
    have p := within p₀ (Set.mem_toFinset.mp s.1) (Set.mem_toFinset.mp l.1) t.le
      (resident p₀ l.2)
    have y : spot x i f ∈ nodes n x := mem_nodes.mpr ⟨g₀ f (Nat.zero_le _) _ l.2,l.2⟩
    exact ⟨v,(a.suffix _ (b.node p₀ g₀) b.2 _ y t (Set.mem_toFinset.mpr p)).1⟩
  exact b

theorem alive.there (b : alive x u i d) :
    link x y u σ i d (depthAt x y u (spot x i d)) :=
  ⟨b,((a.aligned _ (b.node p₀ g₀) b.2).depth _ (members p₀ b.1).1).symm⟩

theorem link.next (b : link x y u σ i d e) (t : d ≤ f) (v : f < Level.extent x i.val)
    (w : d + g = e + f) : link x y u σ i f g :=
  ⟨alive.next p₀ g₀ a b.1 t v,by have := b.2;omega⟩

theorem link.exact (b : link x y u σ i d e) :
    depthAt x y u (spot x i d) = e :=
  Nat.add_right_cancel ((alive.there p₀ g₀ a b.1).2.trans b.2.symm)

end NR15.Flag.Aux.Ridge

