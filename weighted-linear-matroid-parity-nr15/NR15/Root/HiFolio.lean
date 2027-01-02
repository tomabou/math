import NR15.Root.HiParallel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

def log (n : ℕ) : Log := (tab 0 n id,fun _ => 4)
def next (x y : Cabinet F) (j : Fin n) (a : ℕ) :=
  depthAt x y (log n) (j,a)

structure Folio (x y : Cabinet F) (f g : Replace.Packet F)
    (r w : Fin n → Fin n) (A B : Matrix (Fin n) (Fin n) F) : Prop where
  old : Catalog n x f
  new : Catalog n y g
  shadow : Shadow n f g 3
  left : Twig.Archive x r A
  right : Twig.Archive y w B
  stamps : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val) ∧ Pile.Sums i.val (y.2 i.val)
  trueDepth : ∀ i : Fin n, TrueDepth (x.2 i.val) ∧ TrueDepth (y.2 i.val)
  same : ∀ i : Fin n, 4 < depth x i.val → bottom x i = bottom y i ∧
    leafPrice n x i = leafPrice n y i
  raw : ∀ i j : Fin n, 3 < depth x i.val → 3 < depth x j.val → A i j = B i j
  shade : Level.count x = Level.count y

structure Selected (x y : Cabinet F) (j : Fin n) (a b : ℕ) : Prop where
  owner : j ∈ Level.cell x a j
  cell : Level.cell x a j = Level.cell y b j
  fresh : ∀ i ∈ Level.cell x a j, Stems x y i a b

theorem owner (e : Level.Sound n x) (m : (j,a) ∈ nodes n x) : j ∈ Level.cell x a j := by
  obtain ⟨i,_,l,_⟩ := (mem_nodes.mp m).2
  exact ((Level.layers e.own e.order a).tree j ⟨i,l⟩).here

theorem status (e : Level.Sound n x) (m : (j,a) ∈ nodes n x)
    (w : i ∈ Level.cell x a j) : a < depth x i.val :=
  (Level.step ((Level.layers e.own e.order a).tree j ⟨i,w⟩)
    (owner e m) (mem_nodes.mp m).1).1 i w

namespace Folio
variable (c : Folio x y f g r w A B)
include c

theorem select (m : (j,a) ∈ nodes n x) (v : 3 < a) :
    Selected x y j a (next x y j a) := by
  have z := owner c.left.sound m
  obtain ⟨k,b₁,h₀,q₀⟩ := c.old.row j (mem_nodes.mp m).1
  change above f j U k = a at q₀
  have p := deepen c.old.marked b₁ h₀ (v.trans_eq q₀.symm)
  obtain ⟨l,d⟩ := c.shadow.saved _ p
  have e : (f.2.1.2 k).1 = j.val :=
    (c.old.position b₁ h₀).trans (q₀.symm ▸ z.2)
  have e' : (g.2.1.2 l).1 = j.val := (congrArg Prod.fst (d.data j h₀)).symm.trans e
  let b := above g j V l
  have e₀ : P k = Level.cell x a j := by
    rw [← q₀]; exact c.old.group c.left.sound.own c.left.sound.order b₁ h₀ e
  have e₁ : Q l = Level.cell y b j :=
    c.new.group c.right.sound.own c.right.sound.order d.right (d.mem.mp h₀) e'
  have o (i : Fin n) (u : i ∈ Level.cell x a j) : Stems x y i a b := by
    have l₀ : i ∈ P k := e₀.symm ▸ u
    exact stems c.old c.new c.shadow l₀ p d ((rank c.old.marked b₁ l₀ h₀).trans q₀)
      (rank c.new.marked d.right (d.mem.mp l₀) (d.mem.mp h₀))
      (c.same i (Nat.lt_of_le_of_lt (show 4 ≤ a from v) (status c.left.sound m u))).1
  have u₀ := (o j z).sizes
  have u₁ := (o j z).pos
  have val : next x y j a = b := by
    unfold next depthAt log
    dsimp only
    rw [tab_in _ _ j.isLt]
    change Level.extent y j.val - (Level.extent x j.val - a) = b
    rw [c.left.extent j,c.right.extent j]
    omega
  rw [val]
  exact ⟨z,e₀.symm.trans (d.area.trans e₁),o⟩

end Folio
end Logbook
end NR15.Root.High
