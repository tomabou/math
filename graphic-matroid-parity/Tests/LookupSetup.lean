import Tests.Lookup
import GMP.Audit.Sublinear
import GMP.Execution.Scalar
import GMP.Execution.Erase

/-!
# A local Boolean product paid for from the original scalar inputs

Start with a vertex count and two relation numbers. Compute the parameters,
build all three copies of the search table and then select a position of
the product if it has any. The choice is a certificate about a single
matrix entry, or the assertion that the product is empty.
-/

namespace GMP.Search.Lookup

open GMP.Execution GMP.Queries.Digit Dials Mini

def startup (n : ℕ) : Cost.Run Forge.Kits :=
  Cost.bind (Dials.calculate n) fun s => Forge.kits s.2.1.1

theorem startup_checked : Cost.Checked Bit startup := by
  certify_cost [Dials.calculate_checked,Forge.kits_checked]

theorem startup_eq (n : ℕ) :
    (startup n).1 = (Forge.kits (slots n)).1 ∧
    (startup n).2 ≤ 101 + 48 * Time.width n + (Forge.kits (slots n)).2 := by
  obtain ⟨same,bound⟩ := Dials.calculate_spec n
  have le : order n ≤ Time.width n := Outer.width_le _
  simp only [startup,Cost.bind,same,values]
  exact ⟨trivial,by omega⟩

private theorem small (q : ℕ) : ∃ N, ∀ n ≥ N, q * Time.width n ≤ n := by
  obtain ⟨C,_,big⟩ := Time.absorb (a := 1) 2 (by norm_num)
  let d := ⌈C⌉₊
  refine ⟨q^2*d+1,?_⟩
  intro n hn
  have h : Time.width n ^ 2 ≤ d * n := by
    have h₁ := big n (by omega)
    rw [Time.W,Time.scale_one] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (show C ≤ (d : ℝ) from Nat.le_ceil C) (Nat.cast_nonneg _))
    exact_mod_cast h₂
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← Nat.mul_assoc,pow_two n]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt hn)

private theorem tiny (q : ℕ) :
    ∃ N, ∀ n ≥ N, q * ((startup n).2 + 87) ≤ n := by
  obtain ⟨K,h⟩ := small (2*q*236)
  obtain ⟨L,t⟩ := Audit.sublinear (2*q)
  refine ⟨K+L+1,?_⟩
  intro n hn
  have hw := Time.width_pos (show 0 < n by omega)
  have a := h n (by omega)
  have b := t n (by omega)
  have d : (startup n).2 + 87 ≤
      236 * Time.width n + (Audit.Length (Forge.kits (slots n)).1 +
        (Forge.kits (slots n)).2) := by
    have c := (startup_eq n).2
    omega
  have e := Nat.mul_le_mul_left (2*q) d
  rw [Nat.mul_add (2*q) (236*Time.width n),← Nat.mul_assoc (2*q) 236,
    Nat.mul_assoc 2 q ((startup n).2+87)] at e
  dsimp only at b
  omega

abbrev Generator := Code Bit ℕ Forge.Kits

def generated (c : Generator) : Code Bit (ℕ × ℕ × ℕ) Choice :=
  .input .swap (.pipe (.frame c)
    (.input (.comp .swap (.split .fst .arg)) (.observe firstPair.protect)))

theorem compiled : ∃ c : Generator, ∃ D : ℕ, 0 < D ∧
    ∀ n, (c.eval n).1 = (Forge.kits (slots n)).1 ∧
      (c.eval n).2.length ≤ D*(startup n).2 := by
  obtain ⟨p,eq⟩ := checked_iff.mp startup_checked
  obtain ⟨c,rfl⟩ := Code.realize p
  obtain ⟨D,pos,ok⟩ := c.scalar_spec
  refine ⟨c,D,pos,?_⟩
  intro n
  obtain ⟨same,_,high⟩ := ok n
  have a : (c.base.eval n).1 = (startup n).1 := congrArg Prod.fst (eq n)
  have b : (c.base.eval n).2.length = (startup n).2 := congrArg Prod.snd (eq n)
  exact ⟨same.trans (a.trans (startup_eq n).1),b ▸ high⟩

def Paid (c : Generator) (n a b : ℕ) (R S : Rel) : Prop :=
  let runs := (generated c).eval (n,a,b)
  Picks (slots n) (chain (slots n) R S) runs.1 ∧
  runs.2 = (c.eval n).2 ++ .assign :: checkedPair ∧
  runs.2.length = (c.eval n).2.length + 87

theorem trace {c : Generator} {n a b : ℕ} {R S : Rel}
    (eq : (c.eval n).1 = (Forge.kits (slots n)).1)
    (hn : 0 < n) (p : Represents (slots n) a R) (q : Represents (slots n) b S) :
    Paid c n a b R S := by
  have v := (Audit.relations hn).1.1
  obtain ⟨o,hit,_,_,out,_,_,bill,_⟩ :=
    witness v ((by decide : 0 < 32).trans_le (slots_lb n)) p q
  have run : (generated c).eval (n,a,b) = (o,(c.eval n).2 ++ .assign :: checkedPair) := by
    change Execution.join (c.eval n) (fun t => firstPair.protect.eval (t.1,a,b)) = _
    simp only [Execution.join,eq,out]
  unfold Paid
  rw [run]
  refine ⟨hit,rfl,?_⟩
  change ((c.eval n).2 ++ .assign :: checkedPair).length = _
  rw [List.length_append,List.length_cons,bill]

/-- The prefix includes calculation of the parameters and all three
tables. The eighty-seven events include the handoff after this prefix.
Every fixed multiple of the complete cost eventually fits within n. -/
theorem local_product :
    ∃ c : Generator,
      (∀ (n a b : ℕ) (R S : Rel), 0 < n →
        Represents (slots n) a R → Represents (slots n) b S → Paid c n a b R S) ∧
      ∀ r : ℕ, ∃ N, ∀ n ≥ N, ∀ (a b : ℕ) (R S : Rel),
        Represents (slots n) a R → Represents (slots n) b S →
        r * ((generated c).eval (n,a,b)).2.length ≤ n := by
  obtain ⟨c,D,pos,ok⟩ := compiled
  refine ⟨c,fun n _ _ _ _ hn p q => trace (ok n).1 hn p q,?_⟩
  intro r
  obtain ⟨K,big⟩ := tiny (r*D)
  refine ⟨K+1,?_⟩
  intro n hn a b R S p q
  have bill := (trace (ok n).1 (by omega) p q).2.2
  change ((generated c).eval (n,a,b)).2.length = (c.eval n).2.length + 87 at bill
  rw [bill]
  refine le_trans ?_ (big n (by omega))
  rw [Nat.mul_assoc,Nat.mul_add D]
  apply Nat.mul_le_mul_left
  have lim := (ok n).2
  omega

end GMP.Search.Lookup

