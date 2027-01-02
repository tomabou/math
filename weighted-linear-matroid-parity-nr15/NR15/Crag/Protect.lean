import NR15.Crag.Seal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crag

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge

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

variable {R : Refill.File F} {L : Set (Fin n)} {D : Plate F n}
  {u v : Fin n → Fin n → F} {φ : Ext F (Fin n → F) →ₗ[F] F}
open NR15.Lith

theorem protect {Y : Tableau F} {Z : Set (Fin n)} (u : Untouched r Y s f B Z)
    (c : Catalog n x f) (z : Twig.Archive x w (readable n Y))
    (h : ∀ i : Fin n, 3 < depth x i.val → bottom x i = (r i).val)
    (q : Quotes.Exact n x Y.2) (sum : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val))
    (t : ∀ i : Fin n, TrueDepth (x.2 i.val)) :
    Stable x (readable n Y) B Z := by
  obtain ⟨R,g,rfl,rfl,_,label,proof⟩ := u
  intro j a m d y
  obtain ⟨k,b,v,l,p⟩ := available c z.sound m
  obtain ⟨⟨i,D,v₁,e⟩,g₁⟩ := proof k b (v.symm ▸ y)
  have eq : i = j := Fin.ext ((e.head i e.held).symm.trans ((top e.held).trans l))
  subst i
  have rel : ∀ i ∈ Old.area n R.tape k, Relation x R i a (k+1) := by
    intro i r
    have w := (c.bound b r)
    rw [p i r] at w
    exact relate c b r (p i r) ((h i (d.trans w)).trans (label i).symm)
  rw [← v]
  have tree := z.get (Logbook.owner z.sound m)
  rw [← v] at tree
  refine ⟨D,v₁,mirrored tree (mem_nodes.mp m).1 e rel,fun i l =>
    rate e l q (sum i) z.sound.own (t i) (rel _ l),?_⟩
  intro i w j l b₀ a b h₀ h₁ t₀ t₁
  exact g₁ a b h₀ h₁ (e.bound i w j l b₀ a b h₀ h₁ t₀ t₁)

end NR15.Crag
