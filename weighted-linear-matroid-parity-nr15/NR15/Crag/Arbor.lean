import NR15.Crag.Relation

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

theorem relate (c : Catalog n x R.tape) (d : k < R.count) (m : i ∈ Old.area n R.tape k)
    (e : above R.tape i R.count k = a) (root : bottom x i = R.root i.val) :
    Relation x R i a (k+1) := by
  have y : count R.tape i k + 1 + a = depth x i.val :=
    e ▸ (up m d).trans (c.height i)
  have w : count R.tape i (k+1) = depth x i.val - a := by rw [succ m]; omega
  exact ⟨root,by omega,(recorded ..).trans w,fun _ u => memory c d (w.symm ▸ u)⟩

structure Arbor (x : Cabinet F) (A : Matrix (Fin n) (Fin n) F) (a : ℕ)
    (j : Fin n) (L : Set (Fin n)) (D : Plate F n) (v : Fin n → Fin n → F) : Prop where
  piles : ∃ y, D.Points y L ∧ ∀ i ∈ L, Twig.Clone (past x a i) (y i)
  cells : ∃ p P₁ r u, D.Inside p j L P₁ ∧ Children A r j L D u v ∧
    (∀ z ∈ centers D.pin L, Shelf p D.price D.old z (D.cell z) (D.parts z)) ∧
      ∀ i ∈ L, TrueDepth (D.old i)
  entry : ∀ i ∈ L, ∀ k ∈ L, Slice.inside x a i.val k.val = D.K i k

theorem arbor (c : Twig.Rich x r A a j L) (m : a < depth x j.val) :
    ∃ D v, Arbor x A a j L D v := by
  obtain ⟨D,p,P₁,u,v,d,b,l,s,h⟩ := c.parents m
  refine ⟨D,v,⟨_,d,fun i _ => ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩,⟨p,P₁,r,u,b,l,s,h⟩,?_⟩
  intro i e j q
  rw [Twig.inside,d.entry i e j q]

theorem mirrored (c : Twig.Rich x w A a j L) (m : a < depth x j.val)
    (z : Isle R r A φ k L j D v) (h : ∀ i ∈ L, Relation x R i a (k+1)) :
    Arbor x A a j L D v := by
  obtain ⟨P₁,t⟩ := z.legal
  obtain ⟨u,y⟩ := z.links
  obtain ⟨e,p,P₂,u₀,v₀,d,b,l,s,g⟩ := c.parents m
  have cl := fun i p => (h i p).clone
  refine ⟨⟨_,z.points,cl⟩,⟨_,P₁,r,u,t,y,z.shelf,fun i w => (z.past i w).1⟩,?_⟩
  intro i g₀ j g₁
  rw [Twig.inside,d.entry i g₀ j g₁]
  exact Twig.same_entry l b s g y t (Twig.parallel d z.points cl)
    (fun _ _ _ _ => rfl) g₀ g₁

end NR15.Crag
