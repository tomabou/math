import NR15.Root.StrollVeto
import NR15.Root.RealmClaim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

structure Scope (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i)
    (h : Axis I Y → Axis I Y) (W : Finset I) (S : Finset (Axis I Y)) : Prop where
  realm : Realm rank o a S h
  within : Within K rank o a W S
  no : NoCycle K rank o a
  grade : ∃ χ, Graded K χ Bool.not

variable (w : Scope K rank o a h W u.S)
    (rg : Stroll.Ring K h (priority I rank) ι χ (namesOf Y W) D v u u₁ Q x s l)
    (g : Good K h (priority I rank) ι χ (namesOf Y W) D N permit v u₁)
include w rg g

theorem Scope.last :
    ∃ i, x = pivot I o a i ∧ Terminal K rank o a u₁.S Q h W u₁.R u₁.V u₁.e i := by
  have f := rg.line.arms.star
  have p : x ∈ u.S := rg.stars.symm ▸ mem_union_right _ f.mem
  obtain ⟨i,b,_,_,y,_⟩ := w.realm.form _ p
  have y' := f.1.symm.trans y
  have h₀ : Scope K rank o a h W (u₁.S ∪ Q) := rg.stars ▸ w
  exact ⟨i,y',h₀.realm,h₀.within,w.no,w.grade,y' ▸ f,rg.fits.off,
    g.rack.packed.surface.toFile,rg.fits.wall⟩

variable (q : WindowAt K D ι χ v.1.2 u₁.c c' u₁.d d₀ D')
    (r : Gate.Settled (Cargo.panel c') D' mask)
include q r

theorem Scope.dismiss (f : ∀ j < Gate.tests u₁.d.1, Gate.denied (Cargo.panel c') D' d₀.1 j) :
    Scope K rank o a h W u₁.S := by
  obtain ⟨i,rfl,z⟩ := w.last rg g
  refine ⟨z.realm.slice subset_union_left z.file.yard.all,z.shrink ?_,w.no,w.grade⟩
  exact fun _ p l => rg.veto g q r f p l

theorem Scope.accept (p : k₀ < l.length)
    (y₁ : ∀ j < Gate.tests u.d.1+k₀, Gate.denied (Cargo.panel c') D' d₀.1 j)
    (b : Best u₁.R (Hall.test K u₁.V u₁.e (forkPair x l[k₀]) (Hall.incoming u₁.e)) P) :
    ∃ i, x = pivot I o a i ∧ Claim K rank o a u₁.S Q h W u₁.R u₁.V u₁.e i l[k₀] P := by
  obtain ⟨i,rfl,z⟩ := w.last rg g
  obtain ⟨u,n⟩ := (rg.line.arms.all _).mp (List.getElem_mem p)
  refine ⟨i,rfl,z,u,n,?_,b⟩
  exact fun _ y l h => rg.higher g q r p y₁ y l h

end NR15.Root.Board
