import NR15.Root.MdFrontier
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

variable {z : Lens F} {I : Finset ℕ} {j t : ℕ} {r : Size} {a : Fin n}
local notation "κ₀" => (orderTag n (tape z))
local notation "lit" => (tone z n)
local notation "wide" => (z.selected r n)

theorem identified (b : Lock κ₀ o c θ π χ l a₀) :
    z.zone (o+c.nodes) a.val = true ↔ a ∈ c.zone := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := b
  exact y.area a

structure Ready (z : Lens F) (r : Size) (c d : Upper (Fin n)) (I : Finset ℕ)
    (θ : Fin n → Fin n) (π τ : Fin n → ℤ) (Q : FamilyOut F (Fin n))
    (A₀ : Op) : Prop where
  width : z.width = n
  tape : Upper.Kept (orderTag n z.tape).Known true 0 d θ π τ (signs (z.tone n)) Q A₀
  depth : z.depth = d.nodes
  ripe : Ripe d
  freeze : Choice (z.selected r n) z.gauge 0 c d I

variable (y : Ready z r c d I θ π τ Q A₀)
include y

theorem Ready.odd (a : Fin n) : signs lit a % 2 = 1 := by
  unfold signs
  split <;> decide

theorem Ready.name (p : j ∈ I) :
    z.zone j a.val = true ↔ a ∈ (cell j 0 d).1.zone := by
  let v : vertices I := ⟨j,p⟩
  by_cases e : Nonempty (Fin n)
  · haveI : NeZero n := ⟨Nat.ne_zero_of_lt (Classical.choice e).isLt⟩
    obtain ⟨_,u⟩ := y.freeze.canonical.lock y.tape y.odd
    have z₀ := u.records v
    change Lock κ₀ (j - (cell j 0 d).1.nodes) (cell j 0 d).1 θ π _ (cell j 0 d).2 _ at z₀
    have t := identified (z:=z) (a:=a) z₀
    have p : (cell j 0 d).1.nodes ≤ j := by
      have p := (u.layout.every (mem_univ v)).1
      rwa [zero_add] at p
    rwa [Nat.sub_add_cancel p] at t
  exact (e ⟨a⟩).elim

theorem Ready.reaches (p : j ∈ I) : wide {a : Fin n | z.zone j a.val} := by
  rw [show {a : Fin n | z.zone j a.val} = (cell j 0 d).1.zone from Set.ext fun a => y.name p]
  exact y.freeze.chosen p

theorem Ready.queries : Sight n z I wide (z.chooseSlot r) := by
  refine ⟨y.width,?_,fun _ p => y.reaches p,fun _ p => (y.reaches p).1.2,?_,?_,?_⟩
  · intro j p
    rw [y.depth]
    simpa only [zero_add] using (y.freeze.size p).2
  · intro a
    rw [proposal z a,y.depth]
    exact y.freeze.detect y.ripe y.tape y.odd a
  · intro j _
    exact z.choose_iff r j y.width
  intro j p k q a b m
  have s := y.freeze.canonical
  let i : vertices I := ⟨j,p⟩
  let i' : vertices I := ⟨k,q⟩
  by_contra e
  exact Set.disjoint_left.mp (s.section_of (mem_univ i) y.tape.clean.build.separate
    (mem_univ i') (fun l => e (congrArg Subtype.val l))) ((y.name p).mp b) ((y.name q).mp m)

theorem Ready.bound :
    I.card * (r.2.2+1) ≤ mass r lit Set.univ := by
  let s : vertices I → Set (Fin n) := fun i => (tree d I i).zone
  have a := y.freeze.canonical
  have e : ∀ i j, i ≠ j → Disjoint (s i) (s j) :=
    fun i j => a.section_of (mem_univ i) y.tape.clean.build.separate (mem_univ j)
  have p : ∀ i, big r lit (s i) := fun i => (y.freeze.chosen i.property).1
  simpa [vertices] using mass_bound r lit s e p

def cover (z : Lens F) (r : Size) := query (z,r)

theorem Ready.hit (p : j ∈ I) (a : Fin n) :
    cover z r a.val = j ↔ a ∈ (cell j 0 d).1.zone :=
  (y.queries.matching a p).trans (y.name p)

theorem Ready.empty (a : Fin n) (e : ∀ j ∈ I, a ∉ (cell j 0 d).1.zone) :
    cover z r a.val = z.depth :=
  y.queries.clear a (fun j p m => e j p ((y.name p).mp m))

theorem Ready.pair (a : Fin n) :
    cover z r a.val = z.depth ∨ cover z r a.val ∈ I := by
  by_cases e : ∃ j ∈ I, a ∈ (cell j 0 d).1.zone
  · obtain ⟨j,p,t⟩ := e
    exact Or.inr (((y.hit p a).mpr t).symm ▸ p)
  exact Or.inl (y.empty _ (fun j p t => e ⟨j,p,t⟩))

theorem Ready.clear (a : Fin n) :
    cover z r a.val < z.depth ↔ a ∈ c.hidden := by
  have s := y.freeze.canonical.filling
  constructor
  · intro p
    have b := (y.pair a).resolve_left p.ne
    exact s.subset (mem_univ (⟨_,b⟩ : vertices I)) ((y.hit b a).mp rfl)
  intro p
  obtain ⟨g,_,q⟩ := (s.complete p)
  rw [(y.hit g.property a).mpr q]
  exact y.queries.narrow _ g.property

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
