import NR15.Root.BeginTable

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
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
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {d ℓ : ℕ} (init : Board.Setup M W o rank γ id v)
abbrev stars (I : Type) [Fintype I] [DecidableEq I] (rank : ∀ i,Y i → ℕ) (o : ∀ i,Y i) :=
  activeSet rank o o (univ : Finset (Axis I Y))
abbrev owner (I : Type) [Fintype I] [DecidableEq I] (rank : ∀ i,Y i → ℕ) (o : ∀ i,Y i) :=
  activeOwner rank o o (univ : Finset (Axis I Y))

theorem all_stars (I : Type) [Fintype I] [DecidableEq I] (rank : ∀ i,Y i → ℕ)
    (o : ∀ i,Y i) : Realm rank o o (stars I rank o) (owner I rank o) :=
  active_realm .. 

theorem full (r : Slots.Weak rank o b) : extra I o o b ⊆ stars I rank o := by
  intro x t
  obtain ⟨i,e,t⟩ := mem_extra.mp t
  have z : tip I b i ∈ stars I rank o :=
    active_tip.mpr ⟨mem_univ _,(r i).resolve_left e.symm⟩
  rcases t with rfl|rfl
  · exact (all_stars I rank o).pair z
  exact z

include init

theorem scope (a : NoCycle (remaining M o o ∅) rank o o) :
    Scope (remaining M o o ∅) rank o o (owner I rank o) (W \ ∅) (stars I rank o) :=
  ⟨all_stars ..,fun _ r _ _ _ => full r,a,_,(Phase.initial 1 1 init).cur.graded⟩

theorem names (p : 0 < total v) (t : 0 < d) :
    ∃ φ, Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v d φ := by
  obtain ⟨r₀,u₀,_⟩ := init.bij.surjOn p
  let a : Axis I Y := Sum.inl r₀
  have back (i : ℕ) : ∃ y : Axis I Y, i ∈ Gate.rows (table v d) →
      y ∈ namesOf Y (W \ ∅) ∧ slot v id y = i ∧ Gate.hue (table v d) i = color γ y := by
    by_cases w : i ∈ Gate.rows (table v d)
    · have h := row.mp w
      obtain ⟨k,l,rfl⟩ := init.bij.surjOn h.1
      rw [init.kind k l] at h
      rcases k with (k|j)|k
      · refine ⟨unit Y k,fun _ => ⟨mem_image.mpr ⟨k,mem_sdiff.mpr ⟨l,notMem_empty _⟩,rfl⟩,rfl,?_⟩⟩
        rw [hue w,Bool.eq_iff_iff,decide_eq_true_eq]
        exact init.color _ l
      · exact (by cases h.2)
      exact (by cases h.2)
    exact ⟨a,fun x => (w x).elim⟩
  choose φ h using back
  refine ⟨φ,p,t,fun _ x => (h _ x).1,fun _ x => (h _ x).2.1,fun _ x => (h _ x).2.2,?_⟩
  intro x w
  obtain ⟨k,x,rfl⟩ := mem_image.mp w
  have u : Port.present W o (.inl (.inl k)) := (mem_sdiff.mp x).1
  have q := (row (b:=d) (v:=v)).mpr ⟨init.lt u,init.kind _ u⟩
  refine ⟨q,init.inj ?_ (at_unit.mpr u) (h _ q).2.1⟩
  obtain ⟨y,v,t⟩ := mem_image.mp (h _ q).1
  rw [slot_unit,← t]
  exact at_unit.mpr (mem_sdiff.mp v).1

end NR15.Root.Board.Begin
