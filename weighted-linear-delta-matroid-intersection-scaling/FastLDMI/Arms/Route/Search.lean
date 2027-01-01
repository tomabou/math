import FastLDMI.Arms.Route.Unique

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {X : Site V K}
    {P Q : List (Site V K)} {s t u : Finset V} {f r : V → K}
    {a b : List V} {n m l k : ℕ} {E : Engine V K} {D : Splitter V K}

/-! # A deterministic maximal packet for two specified probes -/

inductive Search (d : Axis V) (h : V → V) (B : Matrix V V K)
    (D : Splitter V K) (s : Finset V) (f r : V → K) : List V → ℕ → Prop
  | combine {P u a i j} : Pour d h B s f P u i → Run B D P f r a j →
      Search d h B D s f r a
        (i+j+steps [.read,.read,.jump,.read,.jump,.read,.read,.jump,.read,.write])

theorem Search.same (p : Search d h B D s f r a n) (q : Search d h B D s f r b m)
    (e : Determined D) : a = b ∧ n = m := by
  cases p with
  | combine t u =>
    cases q with
    | combine v w =>
      obtain ⟨rfl,rfl,rfl⟩ := t.same v
      obtain ⟨rfl,rfl⟩ := u.same w e
      exact ⟨rfl,rfl⟩

variable [Fintype V]

theorem search (d : Axis V) (c : Clean h B s) (x : Splits h B D l)
    (g : s.card ≤ 2^k) (f r : V → K) :
    ∃ a n, Search d h B D s f r a n := by
  obtain ⟨_,_,_,w⟩ := poured d f c
  obtain ⟨_,_,e⟩ := ((w.correct c).1.flow.program d g x r).1
  exact ⟨_,_,.combine w e⟩

theorem Search.correct (w : Search d h B D s f r a n)
    (c : Clean h B s) (x : Splits h B D l) (g : s.card ≤ 2^k) :
    a.Nodup ∧ Answer h B s f r a.toFinset ∧ n ≤ (budget l k + 45000)*(s.card+1)^2 := by
  cases w with
  | combine q o =>
    obtain ⟨v,b⟩ := q.correct c
    obtain ⟨j,z,t⟩ := (v.flow.program d g x r).2 _ _ o
    refine ⟨j,z,?_⟩
    simp only [steps,List.length_cons,List.length_nil]
    ring_nf at *
    omega

end FastLDMI.Arms.Route

