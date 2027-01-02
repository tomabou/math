import NR15.Root.HiFolio
import NR15.Root.HiCash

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

namespace Selected
variable (p₀ : Selected x y j a b)
include p₀

theorem mapped (m : (j,a) ∈ nodes n x) : (j,b) ∈ nodes n y := by
  refine mem_nodes.mpr ⟨(p₀.fresh j p₀.owner).next,?_⟩
  change Packing.IndexStack.wide j (Level.cell y b j)
  rw [← p₀.cell]
  exact (mem_nodes.mp m).2

theorem trial (m : i ∈ Level.cell x a j) :
    Slice.trial x a i.val = Slice.trial y b i.val := by
  have t : i ∈ Level.cell y b j := p₀.cell ▸ m
  rw [Slice.trial,Slice.trial,m.2,t.2,(p₀.fresh _ m).scalar]

variable (c : Folio x y f g r w A B)
include c

theorem inside (u : 3 < a) (k : Fin n) (m : i ∈ Level.cell x a j) (q : k ∈ Level.cell x a j) :
    Slice.inside x a i.val k.val = Slice.inside y b i.val k.val := by
  have z := c.right.get (p₀.cell ▸ p₀.owner : j ∈ Level.cell y b j)
  rw [← p₀.cell] at z
  exact (c.left.get p₀.owner).compare z (p₀.fresh j p₀.owner).pos (p₀.fresh j p₀.owner).next
    (fun _ t => (p₀.fresh _ t).clone)
    (fun l d l' d' => c.raw l l' (u.trans (p₀.fresh _ d).pos) (u.trans (p₀.fresh _ d').pos)) m q

theorem match_node (m : (j,a) ∈ nodes n x) (u : 3 < a) :
    Corresponds x y id (j,a) (j,b) := by
  refine ⟨p₀.mapped m,?_,?_,?_,?_,?_,?_⟩
  · simp only [image_id,region,p₀.cell]
  · intro i u
    have t := (p₀.fresh i (Set.mem_toFinset.mp u)).sizes
    change a+Level.extent y i.val = b+Level.extent x i.val
    rw [c.left.extent i,c.right.extent i]
    omega
  · intro i l k q
    exact (p₀.fresh i (Set.mem_toFinset.mp l)).child.symm.trans q
  · intro i l
    have t := p₀.fresh i (Set.mem_toFinset.mp l)
    exact t.paid (c.stamps i).1 (c.stamps i).2 (c.trueDepth i).1 (c.trueDepth i).2
      c.left.sound.own c.right.sound.own (c.same i (Nat.lt_of_le_of_lt (show 4 ≤ a from u) t.pos)).2
  · intro i l _
    exact p₀.trial (Set.mem_toFinset.mp l)
  intro i l k r _
  have t := Set.mem_toFinset.mp l
  have y := Set.mem_toFinset.mp r
  dsimp only [projected,id]
  rw [p₀.trial t,p₀.trial y,p₀.inside c u k t y,
    p₀.inside c u k p₀.owner y,p₀.inside c u j t p₀.owner]

end Selected

theorem Folio.retained {Z : Set (Fin n)} (c : Folio x y f g r w A B)
    (e : ∀ i : Fin n, i ∉ Z) : Retained x y (log n) id Z := by
  refine ⟨fun i _ => tab_in _ _ i.isLt,Function.injective_id.injOn,
    fun _ _ => by rw [c.shade];rfl,fun _ _ => e _,?_,?_⟩
  · rintro ⟨j,a⟩ m h
    exact (c.select m h).match_node c m h
  rintro ⟨j,a⟩ _ (h : 4 ≤ a) ⟨k,b⟩ v (p : a < b) _
  have g : 3 < b := by omega
  exact ⟨g,fun i l => ((c.select v g).fresh i (Set.mem_toFinset.mp l)).scalar⟩

theorem kept {i : Fin n} (c : Level.Sound n x) (u : survives x (log n) i) :
    3 < depth x i.val := by
  obtain ⟨⟨j,a⟩,m,h,p⟩ := u
  exact (show 3 < a from h).trans (status c m (Set.mem_toFinset.mp p))

end Logbook
end NR15.Root.High
