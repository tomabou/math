import NR15.Root.RealmFlush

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

open scoped Classical in
def eligible (rank : ∀ i, Y i → ℕ) (a : ∀ i,Y i) (S : Finset (Axis I Y)) :=
  S.filter (fun x => match x with
    | .inl (.inr ⟨i,u⟩) => rank i (a i) < rank i u
    | _ => False)

def activeSet (rank : ∀ i, Y i → ℕ) (o a : ∀ i,Y i) (S : Finset (Axis I Y)) :=
  scope o a (eligible rank a S)

def activeOwner (rank : ∀ i, Y i → ℕ) (o a : ∀ i,Y i) (S : Finset (Axis I Y)) :=
  assign o a (eligible rank a S)

theorem eligible_tip :
    tip I b i ∈ eligible rank a S ↔ tip I b i ∈ S ∧ rank i (a i) < rank i (b i) := by
  simp [eligible,tip]

theorem suitable (rank : ∀ i, Y i → ℕ) (a : ∀ i,Y i) (S : Finset (Axis I Y)) :
    Suitable rank a (eligible rank a S) := by
  refine split_axis a (fun x => x ∈ eligible rank a S → ∃ (b : ∀ i, Y i), ∃ i, x = tip I b i ∧ rank i (a i) < rank i (b i)) ?_ ?_ ?_ ?_
  · simp [unit,eligible]
  · simp [hub,eligible]
  · intro b i m
    exact ⟨b,i,rfl,(eligible_tip.mp m).2⟩
  simp [plug,eligible]

theorem active_realm (rank : ∀ i, Y i → ℕ) (o a : ∀ i,Y i) (S : Finset (Axis I Y)) :
    Realm rank o a (activeSet rank o a S) (activeOwner rank o a S) :=
  (suitable rank a S).realm o

theorem active_tip :
    tip I b i ∈ activeSet rank o a S ↔ tip I b i ∈ S ∧ rank i (a i) < rank i (b i) := by
  refine ⟨fun m => eligible_tip.mp ((mem_union.mp m).resolve_right ?_),
    fun g => mem_union_left _ (eligible_tip.mpr g)⟩
  intro p
  obtain ⟨x,t,u⟩ := mem_image.mp p
  obtain ⟨c,j,rfl,_⟩ := suitable _ _ _ _ t
  exact pivot_tip u

theorem pivot_equal (p : a i = b i) : pivot I o a i = pivot I o b i := by
  simp [pivot,plug,p]

theorem pivot_swapped (p : o i ≠ b i) : pivot I o b i = convert I Y (tip I b i) :=
  ite_eq_right p

end NR15.Root.Board
