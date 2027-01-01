import FastLDMI.Meter.High

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def Whole (C : Finset V) (x : Store V K) := ∀ i ∈ C, ∀ j ∈ C, x.m i = x.m j

def Ready (C : Finset V) (x : Store V K) (p : ℤ) (f : V → K) (h : V) :=
  Whole C x ∧ x.q (x.m h) = p ∧ f (x.m h) ≠ 0

theorem zero (z : Scene P C x L) (a : Whole C x) : x.B = 0 := by
  ext i j
  by_cases b : i ∈ C ∧ j ∈ C
  · exact z.forest.between trivial trivial (a i b.1 j b.2)
  exact z.masked (not_and_or.mp b)

theorem single_group (z : Scene P C x L) (a : Whole C x)
    (r : Hunt.Action x.m x.B x.q p f C d) (g : d.mode i = .full) (s : i ∈ C) :
    d.group i = x.m i := by
  refine r.plan.fixed i g fun j e => a j ?_ i s
  exact (Stage.link z r _ _ e).mpr s

variable [DecidableEq K]
theorem solved (z : Scene P C x L) (t : Beam C x.q p f) (v : Axis V) (h : V) :
    Hunt.Code.Solved (z.ready t).proper.model C x.q (-p)
      (Hunt.execute v C x.m (Pulse.cell x.B) x.q p f h).val := by
  rw [Hunt.execute,Pulse.bind_val,Hunt.projected v x.m x.B]
  exact (Hunt.search_spec v h (z.ready t).range (z.ready t).priced
    ((Hunt.TableReader.matrix x.B).tight x.m x.q p f) (z.ready t).proper.facts).1

theorem touch (z : Scene P C x L) (t : Beam C x.q p f) (u : Whole C x)
    (r : h ∈ C) (s : i ∈ C)
    (w : Hunt.Code.Solved (z.ready t).proper.model C x.q (-p) d) (g : d.mode i = .full) :
    Ready C x p f h := by
  have c := (single_group z u ((z.ready t).action w) g s).trans (u i s h r)
  obtain ⟨a,y,_,rfl⟩ := w
  have b := y.valid.label_touch (i:=i) (show a.active i from by
    change a.mode i = .full at g
    rw [Scan.State.active,g]; decide)
  change a.tag i = x.m h at c
  rw [c] at b
  refine ⟨u,?_⟩
  cases k : a.parent i with
  | none =>
    rw [k,Scan.State.row] at b
    change (if x.q (x.m h) = p then f (x.m h) else 0) ≠ 0 at b
    split at b
    · exact ⟨by assumption,b⟩
    contradiction
  | some j =>
    rw [k,Scan.State.row] at b
    have q : tight x.q x.B = 0 := by
      ext i j
      rw [tight_apply,zero z u]; simp
    change (tight x.q x.B *ᵥ _) (x.m h) ≠ 0 at b
    simp [q] at b


end
end FastLDMI.Leap
