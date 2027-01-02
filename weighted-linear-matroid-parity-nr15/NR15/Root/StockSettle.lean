import NR15.Root.StockJoin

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
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}


variable {u : Mem Bool}
variable (r₀ : Record M W U o a rank γ id v y₀)
    (m₀ : Marked v id W o rank (next o a b Z) u)

include r₀ m₀

theorem Record.note_at {n : ℕ} (e : n < total v) (q : (note v u n).1 = true)
    (g : (note v u n).2.1 = id (.inl (.inr i))) :
    (note v u n).2.2 = Port.chosen id o b i := by
  obtain ⟨x,h,rfl⟩ := r₀.bij.surjOn e
  simp only [note,r₀.kind x h,Bool.and_eq_true,decide_eq_true_eq] at q
  simp only [note,r₀.own x h] at g
  rcases x with ((k|j)|⟨j,t⟩)
  · nomatch q.2
  · nomatch q.2
  have f := r₀.bij.injOn (show present W o (.inl (.inr j)) from trivial)
    (show present W o (.inl (.inr i)) from trivial) g
  obtain rfl := Sum.inr.inj (Sum.inl.inj f)
  have s : Sum.inl (.inr ⟨j,t⟩) ∈ Board.stock rank o o W :=
    world_sub ((initial_world r₀.first).mpr ⟨.inr ⟨j,t⟩,h,rfl⟩)
  have p := (m₀.2 _ s).mp q.1
  rcases mem_next.mp p with ⟨i',_,y|y⟩|⟨_,_,y⟩
  · simp [pivot,eq_ite_iff,hub,plug] at y
  · change (Sum.inl (.inr ⟨j,t⟩) : Axis I Y) = Sum.inl (.inr ⟨i',b i'⟩) at y
    have w := Sum.inr.inj (Sum.inl.inj y)
    have eq : j = i' := congrArg Sigma.fst w
    subst i'
    have z := eq_of_heq (Sigma.mk.inj w).2
    subst t
    exact (ite_eq_right (show o j ≠ b j from h)).symm
  cases y

theorem Record.settled : Returns id o b W (W \ (U ∪ Z)) (y₀.1+1) (settle v y₀ u) := by
  refine ⟨rfl,?_,?_⟩
  · intro i
    apply paint_hit (f:=note v u) (n:=total v) (s:=y₀.2.1) (fun j h => r₀.note_at (i:=i) m₀ h)
    by_cases p : a i = b i
    · exact .inl ((r₀.current.arm i).trans (r₀.revise.mpr p))
    have q : tip I b i ∈ next o a b Z := next_tip.mpr ⟨p,rfl⟩
    have h := plain_present r₀.first (m₀.1 q)
    have x : present W o (.inr ⟨i,b i⟩) := h
    have s : u (id (.inr ⟨i,b i⟩)) = true := (m₀.2 _ (m₀.1 q)).mpr q
    refine .inr ⟨_,r₀.bij.mapsTo x,?_,r₀.own _ x⟩
    simp [note,s,r₀.kind _ x,Port.sort]
  intro k hk
  have e : id (.inl (.inl k)) < total v :=
    r₀.bij.mapsTo (show present W o (.inl (.inl k)) from hk)
  have f : u (id (.inl (.inl k))) = true ↔ k ∈ Z :=
    (m₀.2 _ (at_unit.mpr hk)).trans next_unit
  simp only [settle,tab_in _ _ e,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,r₀.current.live k hk,f,mem_union,mem_sdiff]
  tauto

end NR15.Root.Board
