import NR15.Blank.Parent
import NR15.Flag.Cassette
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 Matrix Finset Module Skew NR53.Branched NR53.Wedge
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Recover NR53.Phys NR53.Repair
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {f : Fin n → Fin n → Prop} {c d : Upper (Fin n)}
  {ρ φ : Fin n → Fin n} {χ π τ : Fin n → ℤ} {x : Binder F}
  {U : Parent F (Fin 0) n k f} {D : Fin 0 → Act F n}
local notation "emb" => Function.Embedding.refl (Fin n)


open NR15.Flag.Aux.Cassette
open scoped RoomZero
set_option synthInstance.maxSize 20000
set_option maxRecDepth 4000

abbrev Rest (F : Type) := Ledger.Palette × Ids × Mem (Ledger.Leaf F)

def log (F : Type) [Field F] [DecidableEq F] (n : ℕ) : Binder F :=
  ((Ledger.identity n,blank F (Rest F)),blank F (ArchiveData F))

theorem bound : Binder.Bound (log F n) (nilBase n) (acts F n) 0 := by
  refine ⟨⟨carries_id n,⟨Equiv.refl _,fun i => i.elim0⟩,fun i => i.elim0,
    fun i => i.elim0,fun i => i.elim0,le_rfl⟩,fun i => i.elim0,?_⟩
  intro i
  change (decide (_ < n) && false) = true ↔ _
  exact ⟨by simp,fun ⟨g,_⟩ => g.elim0⟩

theorem now (f : Fin n → Fin n → Prop) (e : Entire c) :
    (floor F f).now c ρ π χ (log F n) 0 (acts F n) :=
  ⟨fun i => i.elim0, synced e, bound⟩

variable {X : Type} {a : I → X} {S : I → ℝ} {w : I → ℕ}

theorem paid (p : Paid F a w S) (b : Budget S) (u : ∀ i, (w i:ℝ) ≤ S i) :
    Paid F a (fun i => log F (w i)) S := by
  have r : Paid F w (fun i => tab 0 (w i) id) S :=
    (Fixed.var (F:=F) (X:=ℕ)).payTab (.num 0) Fixed.right w b u
  exact (p.pair ((p.seq r).pair (p.seq r)) |>.pair
    ((zero (F:=F) (X:=Rest F)).paid a b)).pair ((zero (F:=F) (X:=ArchiveData F)).paid a b)


end NR15.Blank
