import FastLDMI.Arms.DNS.Partner
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Cache at most `3a+1` nonzero columns for each row -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable [DecidableEq K]


def Cached (B : Matrix V V K) (s : Finset V) (a : ℕ) (adj : V → List V) :=
  ∀ i ∈ s, Sample (neighbors B s i) (3*a+1) (adj i)

namespace Cached

omit [DecidableEq V] in
theorem mem (q : Cached B s a adj) (p : i ∈ s) (m : j ∈ adj i) : j ∈ s ∧ B i j ≠ 0 :=
  mem_neighbors.mp ((q i p).sub j m)

theorem len (q : Cached B s a adj) (p : i ∈ s) :
    (adj i).length = min (3*a+1) (degree B s i) := (q i p).length

theorem high (q : Cached B s a adj) (p : i ∈ s) :
    3*a < (adj i).length ↔ 3*a < degree B s i := by rw [q.len p];omega

theorem pivot (q : Cached B s a adj) (p : i ∈ s) :
    2*a < (adj i).length ↔ 2*a < degree B s i := by rw [q.len p];omega

theorem exact (q : Cached B s a adj) (p : i ∈ s) (y : degree B s i ≤ 3*a) :
    j ∈ adj i ↔ j ∈ s ∧ B i j ≠ 0 := by
  have r := (q i p).exact_of_lt (by rw [q.len p];omega)
  rw [← List.mem_toFinset,r,mem_neighbors]

end Cached

def gather (B : Matrix V V K) (a : ℕ) : List V → Seg V → Measured (Seg V × (V → List V))
  | [],T => ⟨(T,fun _ => []),steps [.read,.jump,.write,.write]⟩
  | i :: l,T =>
    let c := contacts B i (3*a+1) T
    let u := gather B a l c.result.1
    ⟨(u.result.1,Function.update u.result.2 i c.result.2),c.time+u.time+
      steps [.read,.jump,.read,.read,.read,.mul,.add,.read,.jump,
       .read,.read,.read,.jump,.read,.read,.read,.write,.write,.write,.write]⟩

structure Gathered (B : Matrix V V K) (xs : List V) (k : ℕ) (s : Finset V)
    (a : ℕ) (l : List V) (T : Seg V) (p : Measured (Seg V × (V → List V))) : Prop where
  index : Index B xs k s p.result.1
  cached : ∀ i ∈ l, Sample (neighbors B s i) (3*a+1) (p.result.2 i)
  time : p.time+reserve xs k p.result.1 ≤ reserve xs k T+4+(expense k (3*a+1)+20)*l.length

theorem Index.gather (g : Index B xs k s T) (a : ℕ) (q : ∀ i ∈ l, i ∈ s) :
    Gathered B xs k s a l T (DNS.gather B a l T) := by
  induction l generalizing T with
  | nil =>
    refine ⟨g,by simp,?_⟩
    simp only [DNS.gather,steps,List.length_cons,List.length_nil];omega
  | cons i l ih =>
    have p := g.contacts (q i List.mem_cons_self) (3*a+1)
    have r := ih p.index (fun _ v => q _ (List.mem_cons_of_mem _ v))
    refine ⟨r.index,?_,?_⟩
    · intro j y
      by_cases e : j = i
      · subst j;simp only [DNS.gather,Function.update_self];exact p.sample
      simp only [DNS.gather,Function.update_of_ne e]
      exact r.cached j ((List.mem_cons.mp y).resolve_left e)
    have y := p.cost
    have z := r.time
    simp only [DNS.gather,steps,List.length_cons,List.length_nil,Nat.mul_succ _ l.length]
    omega

def ceiling (a : ℕ) := 6*a+2
def tariff (k a : ℕ) := 10000*(k+1)*(a+1)

end FastLDMI.Arms.DNS
