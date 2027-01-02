import NR15.Root.BeginComplete
import NR15.Last.Result

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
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



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

def erase (p : Mem Bool) (u : Mem ℕ) (n : ℕ) :=
  paintAll (fun i => (true,u i,false)) p n

theorem erase_iff (p : Mem Bool) (u : Mem ℕ) (n j : ℕ) :
    erase p u n j = true ↔ p j = true ∧ (∀ i < n, u i ≠ j) := by
  induction n with
  | zero => simp [erase,paintAll,NR53.scan]
  | succ n ih =>
    change store (erase p u n) (u n) false j = true ↔ _
    by_cases h : j = u n
    · subst j
      rw [store_same]
      exact iff_of_false Bool.false_ne_true (fun q => q.2 n (Nat.lt_succ_self _) rfl)
    rw [store_other _ _ h,ih]
    constructor
    · refine fun q => ⟨q.1,fun i a => ?_⟩
      obtain rfl|t := eq_or_ne i n
      · exact Ne.symm h
      exact q.2 i (by omega)
    exact fun q => ⟨q.1,fun i a => q.2 i (Nat.lt_succ_of_lt a)⟩

def restore (y : Port.Answer) (z : Last.Answer) : Port.Answer :=
  (y.1+z.1.1,y.2.1,erase (erase y.2.2 z.1.2 z.1.1) z.2 z.1.1)

abbrev Output := Port.Answer × Last.Answer
theorem quick_restore : Quick F (fun x : Output => x.2.1.1) (fun x => restore x.1 x.2) := by
  have y : Quick F (fun x : Output => x.2.1.1)
      (fun x => (x,erase x.1.2.2 x.2.1.2 x.2.1.1)) :=
    (Quick.fixed _ Fixed.var).pair
      (quick_paint (by circuit) (show Fixed F (fun x : Output => x.1.2.2) by circuit)
        (f:=fun x i => (true,x.2.1.2 i,false)) (by circuit))
  unfold restore
  refine Quick.pair (Quick.fixed _ (show Fixed F (fun x : Output => x.1.1+x.2.1.1) by circuit)) (Quick.pair (Quick.fixed _ (show Fixed F (fun x : Output => x.1.2.1) by circuit)) ?_)
  exact y.seq (show Quick F (fun y : Output × Mem Bool => y.1.2.1.1)
    (fun y => erase y.2 y.1.2.2 y.1.2.1.1) from
    quick_paint (by circuit) (show Fixed F (fun x : Output × Mem Bool => x.2) from Fixed.right) (f:=fun x i => (true,x.1.2.2 i,false))
      (by circuit)) (fun _ => rfl)

end NR15.Root.Board.Exit
