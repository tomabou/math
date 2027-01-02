import NR15.Buckets.Send

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Buckets

open NR53 NR15.Run NR15.WP NR15.Gate Finset
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Type} {I : Type*}
  {S : Finset ℕ} {i j k l n m q w b t u a d r v : ℕ} {g f p h : Mem ℕ}
  {δ τ C : ℝ} {e : Mem Bool} {β : Bool}
variable {x : Box} {α : Mem (ℕ × ℕ)}
open Root.Bands (count count_pos)
variable {kr : Batch.Kernel F X} {dr : Batch.Driver X} {sl : Span} {J : ListId}
  {η θ ρ W : ℝ} {dims : Batch.Dims}

theorem pull_has (z : has J j) :
    Gather.pull kr ((dr,sl),J) j = kr.run dr sl j := by
  let w₀ : Batch.Work X := ((dr,sl),J)
  suffices ∀ n ≤ J.1, has (n,J.2) j →
      Gather.scatter J.2 (kr.all w₀) n j = kr.run dr sl j from this _ le_rfl z
  intro n u v
  induction n with
  | zero => obtain ⟨k,m,_⟩ := v;exact False.elim (Nat.not_lt_zero _ m)
  | succ n ih =>
    rw [Gather.scatter]
    by_cases a₀ : j = J.2 n
    · subst j;rw [store_same];exact kr.get _ u
    rw [store_other _ _ a₀]
    obtain ⟨k,y,o⟩ := v
    exact ih (Nat.le_of_succ_le u) ⟨k,lt_of_le_of_ne (Nat.le_of_lt_succ y)
      (fun e => a₀ (o.symm.trans (congrArg _ e))),o⟩

def block (p : Mem ℕ) (b i : ℕ) : Span := (b,tab 0 b fun k => p (k+b*i))

theorem run_cell (z : has J j) (u : 0 < b) :
    vec (Gather.pull kr ((dr,block p b (k/b)),J) j) (p k) = kr.raw dr j (p k) := by
  rw [pull_has z,Batch.Kernel.run,(WP.picked (block p b (k/b)).2 (kr.raw dr j) (block p b (k/b)).1).cells,WP.pick]
  refine ite_eq_left ⟨k%b,Nat.mod_lt k u,?_⟩
  dsimp only [block]
  rw [tab_in _ _ (Nat.mod_lt k u),Nat.mod_add_div]

abbrev Table (F : Type) := Mem (Mem (WP.Vector F))
abbrev Recipe (X : Type) := (Batch.Driver X × Mem ℕ) × (ℕ × ℕ) × Box
def piece (v : Recipe X) (i : ℕ) : Batch.Work X :=
  ((v.1.1,block v.1.2 v.2.1.2 i),v.2.2 i)
def many (v : Recipe X) := count v.2.1.1 v.2.1.2
def run (kr : Batch.Kernel F X) (v : Recipe X) : Table F :=
  tab (fun _ => empty F) (many v) fun i => Gather.pull kr (piece v i)

theorem run_eq (u : 0 < b) (l : k < n) (z : has (x (k/b)) j) :
    vec (run kr ((dr,p),(n,b),x) (k/b) j) (p k) = kr.raw dr j (p k) := by
  have g : k/b < many ((dr,p),(n,b),x) := Nat.lt_succ_of_le (Nat.div_le_div_right l.le)
  rw [run,tab_in _ _ g];exact run_cell z u

theorem quick_piece :
    Quick F (fun x : Recipe X × ℕ => x.1.2.1.2) (fun x => piece x.1 x.2) := by
  let n (x : Recipe X × ℕ) := x.1.2.1.2
  have h := Quick.fixed (F:=F) n Fixed.var
  have z := Gate.tab_quick (F:=F) (n:=n) (z:=fun _ => 0)
    (f:=fun x => x.1.1.1.2 (x.2+x.1.1.2.1.2*x.1.2)) (by unfold n;circuit)
    (by circuit) (by circuit)
  exact (h.first.first.first.pair (h.first.second.first.second.pair z)).pair
    (Quick.fixed n (show Fixed F (fun x : Recipe X × ℕ => x.1.2.2 x.2) by circuit))


end NR15.Buckets
