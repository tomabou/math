import WLMI.Generator.SetupCode
import Mathlib.NumberTheory.Bertrand
import WLMI.Generator.StageEntry

/-!
# Finding an extension degree in the dimension program

The computation scans a polynomial in the logarithmic scale. Primality
of each candidate is evaluated by testing possible proper divisors.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

theorem Test.below (n : C → ℕ) (p : C → ℕ → Prop) [∀ i k, Decidable (p i k)]
    (hn : Ix C n) (sn : Short C n)
    (hp : ∀ {E : Zone} {j : E → C}, Pull C E j →
      ∀ {k : E → ℕ}, Ix E k → Short E k → Test E (fun i => p (j i) (k i))) :
    Test C (fun i => ∃ k < n i, p i k) := by
  apply Makes.iterate (Y:=.bit) (v:=fun i m => decide (∃ k < m, p i k)) hn.run sn
  · exact (Makes.bit false).change (by simp)
  intro E j h k ek sk _ prev
  have q : Test E (fun i => ∃ u < k i, p (j i) u) := prev
  exact (q.or (hp h ek sk)).congr fun _ => Nat.exists_lt_succ_right.symm

theorem Ix.prime (e : Ix C f) (s : Short C f) : Test C (fun i => (f i).Prime) := by
  have hf : Test C (fun i => ∃ k < f i, 2 ≤ k ∧ k ∣ f i) := by
    apply Test.below f (fun i k => 2 ≤ k ∧ k ∣ f i) e s
    intro E j h k ek _
    exact (((Ix.const 2).le ek).and (((e.pull h).mod ek).eq (.const 0))).congr
      (fun _ => and_congr_right fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  exact (((Ix.const 2).le e).and hf.neg).congr fun _ => by
    rw [Nat.prime_def_lt']
    push Not
    exact and_congr_right fun _ => forall_congr' fun _ => forall_comm

def degree (n : ℕ) := Nat.find (Nat.exists_infinite_primes (n+1))

theorem prime_degree (n : ℕ) : (degree n).Prime ∧ n < degree n :=
  (Nat.find_spec (Nat.exists_infinite_primes (n+1))).symm

theorem degree_le (h : 0 < m) : degree m ≤ 2*m := by
  obtain ⟨d,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m h.ne'
  exact (Nat.find_min' _ ⟨a,p⟩).trans b

theorem Ix.degree (e : Ix C f) (s : Short C f) (hf : ∀ i, 0 < f i) :
    Ix C (fun i => Setup.degree (f i)) := by
  apply Ix.short_search (((Short.const 2).mul s).down fun i => degree_le (hf i))
  intro D j p u eu su
  have v := Test.below _ (fun i k => f (j i)+1 ≤ k ∧ k.Prime) eu.succ (su.add (.const 1))
    (by
      intro E z q k ek sk
      exact (((e.pull (p.trans q)).succ).le ek).and (ek.prime sk))
  apply v.congr
  intro i
  unfold Setup.degree
  simp only [Nat.find_le_iff,Nat.lt_succ_iff]

end WLMI.Setup
end

/-!
# Costed construction of solver programs

The program constructed from the dimensions, including its random tape
layout, is the program whose correctness and execution cost are certified.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

/-- A certificate for the exact emitted program in each dimension regime.
In the tall case the inner program is certified at its own square shape. -/
inductive Route (R : Resources) : ℕ → ℕ → Shape → Prop
  | empty {r n : ℕ} (h : r = 0 ∨ n = 0) :
      Route R r n (Twin.code (Tall.emptyRun ℚ r n))
  | easy {r n : ℕ} (h : Domain r n) (hs : n*r^3 ≤ R.threshold r n) :
      Route R r n (Twin.code (certain ℚ r n))
  | trials {r n : ℕ} (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n) :
      Route R r n (Twin.code (R.attemptProgram ℚ h (book R h (R.enough h hs))
        (prime_degree (Epilogue.width R.N n)).1))
  | wide {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) (hw : r^6 < n) :
      Route R r n (Twin.code (Reduce.program ℚ R.q hr hn))
  | tall {r n : ℕ} {s : Shape} (hn : 0 < n) (hr : n < r)
      (inner : Route R n n s) : Route R r n (Tall.surround r R.q hn s)

variable {R : Resources}

def Built (R : Resources) (C : Zone) (r n t d : C → ℕ) : Prop :=
  ∃ shape : C → Shape, Makes C (.draw ⊠ₛ .tree) shape ∧
    ∀ i, Implements (shape i) (r i) (n i) (t i) (d i) ∧ Route R (r i) (n i) (shape i)

theorem Built.enlarge (h : Built R C r n t d) (ht : ∀ i, t i ≤ a i) (hd : ∀ i, d i ≤ b i) :
    Built R C r n a b := by
  obtain ⟨s,hs,w⟩ := h
  exact ⟨s,hs,fun i => ⟨(w i).1.enlarge (ht i) (hd i),(w i).2⟩⟩

theorem Built.split {p : C → Prop} [DecidablePred p] (hp : Test C p)
    (u : Built R (C.pick p) (fun i => r i.val) (fun i => n i.val)
      (fun i => t i.val) (fun i => d i.val))
    (v : Built R (C.pick (fun i => ¬p i)) (fun i => r i.val) (fun i => n i.val)
      (fun i => t i.val) (fun i => d i.val)) : Built R C r n t d := by
  obtain ⟨a,ea,ha⟩ := u
  obtain ⟨b,eb,hb⟩ := v
  let s := fun i => if h : p i then a ⟨i,h⟩ else b ⟨i,h⟩
  refine ⟨s,Makes.split hp ?_ ?_,?_⟩
  · exact ea.change fun i => by unfold s; rw [dite_eq_left i.property]; rfl
  · exact eb.change fun i => by unfold s; rw [dite_eq_right i.property]; rfl
  intro i
  unfold s
  split
  · exact ha _
  · exact hb _

theorem Built.typed {Ω : C → Type} (p : ∀ i, Solver ℚ (r i) (n i) (Ω i))
    (g : Launch C (fun i => draw (p i).coins) (fun i => tree (p i).code))
    (h : ∀ i, Implements (Twin.code (p i)) (r i) (n i) (t i) (d i))
    (e : ∀ i, Route R (r i) (n i) (Twin.code (p i))) :
    Built R C r n t d :=
  ⟨_,g.1.pair g.2,fun i => ⟨h i,e i⟩⟩

end WLMI.Setup
end

/-!
# Choosing the small solver or the verified trials

For the trials, generate the actual prime degree, the cutoff repetition,
the three scalar implementations and the shared tape for all objectives.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Twin (draw world World)
open LV WLMI.Uniform Epilogue Skin.Final Border Flag.Tiers
variable {C E : Zone} {r n t d a b l m : C → ℕ}

stage_fixed WLMI.Epilogue.Resources.attemptProgram [R]

namespace Request
variable (g : Request C r n) {R : Resources} (e : Equipped R)
include g

theorem easy (R : Resources) (h : ∀ i, Domain (r i) (n i))
    (hs : ∀ i, n i * r i^3 ≤ R.threshold (r i) (n i)) :
    Built R C r n (fun i => budget R.commonCost R.exponent (n i) (r i))
      (fun i => 96010*n i*r i^3) := by
  refine Built.typed (fun i => certain ℚ (r i) (n i)) ?_ (fun i => R.easy (h i) (hs i))
    (fun i => .easy (h i) (hs i))
  generate_from [g.rows,g.cols]

include e
theorem trials (h : ∀ i, Domain (r i) (n i))
    (hs : ∀ i, ¬ n i * r i^3 ≤ R.threshold (r i) (n i)) :
    Built R C r n (fun i => budget R.commonCost R.exponent (n i) (r i))
      (fun i => 96010*n i*r i^3) := by
  have hg := fun i => R.enough (h i) (hs i)
  let l := fun i => Epilogue.width R.N (n i)
  have hl (i : C) : 0 < l i := Nat.mul_pos (by decide : 0 < 200) (Nat.succ_pos _)
  have el : Ix C l := by unfold l; generate_from [g.cols]
  have sl : Short C l := by unfold l; generate_from [g.cols]
  have ed := el.degree sl hl
  let B := fun i => book R (h i) (hg i)
  have gen := g.candidate e h hg
  refine Built.typed (fun i => R.attemptProgram ℚ (h i) (B i) (prime_degree (l i)).1)
    ?_ (fun i => R.hard (h i) (hs i) (B i) (prime_degree (l i)).1
      (prime_degree (l i)).2 (degree_le (hl i))) (fun i => .trials (h i) (hs i))
  unfold B
  generate_from [g.rows,g.cols,ed,el,sl,gen]

theorem ordinary (h : ∀ i, Domain (r i) (n i)) :
    Built R C r n (fun i => budget R.commonCost R.exponent (n i) (r i))
      (fun i => 96010*n i*r i^3) := by
  have et : Ix C (fun i => R.threshold (r i) (n i)) := by generate_from [g.cols,g.rows]
  let p := fun i => n i * r i^3 ≤ R.threshold (r i) (n i)
  apply Built.split ((g.cols.mul (g.rows.power 3)).le et)
  · exact (g.pick p).easy R (fun i => h i.val) (fun i => i.property)
  · exact (g.pick fun i => ¬p i).trials e (fun i => h i.val) (fun i => i.property)

end Request

end WLMI.Setup
end
