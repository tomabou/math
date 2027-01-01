import FastLDMI.Numeric.Entry.Layout

/-!
# Recovering a directed price tree from edge cuts

Use the lower endpoint as the edge name. Traversing this edge downward
adds just its own bit to the path from the root. This suffices for the
full first-incident-edge property.
-/
open Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry
variable {V T : Type} [DecidableEq V] {R : Tree T V} {r x y e : V}

def path (R : Tree T V) (v : V) : Finset V := R.edges.filter fun e => R.side e v

def tint (R : Tree T V) (v : V) : Bool := decide ((path R v).card % 2 = 1)

structure Form (R : Tree T V) (r : V) : Prop where
  base : r ∉ R.edges
  domain : R.verts = insert r R.edges
  source : ∀ i ∈ R.edges, R.src i ∈ R.verts
  target : ∀ i ∈ R.edges, R.dst i = i
  trace : ∀ e ∈ R.edges, ∀ i ∈ R.edges,
    R.side e i ↔ e = i ∨ R.side e (R.src i)
  absent : ∀ i ∈ R.edges, R.side i (R.src i) = false

namespace Form
variable (f : Form R r)
include f

theorem vertex (a : x ∈ R.edges) : x ∈ R.verts := by
  rw [f.domain]; exact mem_insert_of_mem a

theorem branch (a : x ∈ R.verts) (b : x ≠ r) : x ∈ R.edges := by
  rwa [f.domain,mem_insert,or_iff_right b] at a

theorem born (a : x ∈ R.edges) : R.side x x = true := (f.trace x a x a).mpr (.inl rfl)

theorem equal (a : x ∈ R.edges) (b : e ∈ R.edges) (n : e ≠ x) :
    R.side e x = R.side e (R.src x) := by
  have t := f.trace e b x a
  simp only [or_iff_right n] at t
  exact Bool.eq_iff_iff.mpr t

theorem cuts (a : x ∈ R.edges) (b : e ∈ R.edges) :
    R.split e (R.src x) (R.dst x) ↔ e = x := by
  rw [Tree.split,f.target _ a]
  by_cases n : e = x
  · subst e; simp [f.absent _ a,f.born a]
  simp [n,f.equal a b n]

theorem level (a : e ∈ R.edges) : (path R e).card = (path R (R.src e)).card+1 := by
  have n : e ∉ path R (R.src e) := by simp [path,f.absent e a]
  have m : path R e = insert e (path R (R.src e)) := by
    ext i
    by_cases p : i ∈ R.edges
    · simp [path,p,f.trace _ p _ a]
    simp [path,p,show i ≠ e from fun g => p (g.symm ▸ a)]
  rw [m,card_insert_of_notMem n]

theorem tinted (a : e ∈ R.edges) : tint R (R.src e) ≠ tint R (R.dst e) := by
  rw [f.target _ a]
  simp only [tint,f.level a,ne_eq,decide_eq_decide]
  omega

theorem constant (b : e ∈ R.edges) (a : x ∈ R.verts)
    (l : (path R x).card < (path R e).card) : R.side e x = R.side e r := by
  induction h : (path R x).card using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases u : x = r
    · rw [u]
    have q := f.branch a u
    have v := f.level q
    have m : e ≠ x := by rintro rfl; omega
    rw [f.equal q b m]
    exact ih _ (by omega) (f.source _ q) (by omega) rfl

theorem different (b : e ∈ R.edges) : R.side e e ≠ R.side e r := by
  rw [← f.constant b (f.source _ b) (by rw [f.level b]; omega),f.absent e b,f.born b]
  decide

end Form
end FastLDMI.Harvest
