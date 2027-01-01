import FastLDMI.TS2.Flat.Requests

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

variable {I : Type} [Fintype I] [DecidableEq I] {p : Strip.Rig I V}
    {U : I → Finset V} {M C : ℕ}

def query (p : Strip.Rig I V) (h : V → V) (B : Matrix V V K) (f : V → K) := do
  let R ← assemble p.u h B p.l f
  requests p R

def factor (l : ℕ) := 180000+rate l*4

theorem query_ok (g : p.Good) (c : Clean h B univ) (q : p.n ≤ p.k)
    (a : p.k ≤ M) (m : 0 < M) (f : V → K) :
    Queries h B f (query p h B f).val ∧ (query p h B f).time ≤ factor p.l*M^2 := by
  obtain ⟨z,b⟩ := assemble_ok p.u f c ((Strip.dimension p.α).le.trans g.size)
  rw [Strip.dimension p.α] at b
  rw [query,bind_val,bind_time]
  refine ⟨requests_ok z q,?_⟩
  have l := requests_time z p
  have j := Nat.mul_le_mul_left (44100+rate p.l) (Nat.pow_le_pow_left
    (show p.n+1 ≤ 2*M by omega) 2)
  have v : p.k*(18+23*p.n+8*p.k+4) ≤ M*(53*M) := by gcongr;omega
  unfold factor
  nlinarith only [b,j,l,v,Nat.pow_le_pow_left (show 1 ≤ M from m) 2]

abbrev Result (I V K : Type) := (I → Finset V) × (I → V → K)

structure Complete (h : V → V) (B : Matrix V V K) (f : V → K)
    (z : Result I V K) : Prop extends Queries h B f z.1 where
  signal : ∀ i, Signal B (z.1 i) f (z.2 i)
  support : ∀ i, Supp (z.1 i) (z.2 i)

theorem Complete.detect {z : Result I V K} (u : Complete h B f z) (r : V → K) :
    hit h B univ f r ↔ ∃ i, r ⬝ᵥ z.2 i ≠ 0 :=
  (u.exact r).trans (exists_congr fun i => u.signal i r)

def run (p : Strip.Rig I V) (h : V → V) (B : Matrix V V K) (f : V → K) := do
  let U ← query p h B f
  let a ← Strip.sweep p h B U f
  Pulse.join U a

def price (C l : ℕ) := factor l + Strip.rate C l + 6

theorem run_ok (g : Strip.Limit p K M C) (c : Clean h B univ) (q : p.n ≤ p.k) (f : V → K) :
    Complete h B f (run p h B f).val ∧
      (run p h B f).time ≤ price C p.l*M^2*p.T := by
  obtain ⟨u,v⟩ := query_ok g.toGood c q g.rows g.positive f
  obtain ⟨x,y⟩ := Strip.bounded g u.whole c f
  simp only [run,bind_val,bind_time,Pulse.join]
  refine ⟨⟨u,fun i => (x i).1,fun i => (x i).2⟩,?_⟩
  have a := Nat.le_mul_of_pos_right (factor p.l*M^2) g.pos
  have b : 1 ≤ M^2*p.T := Nat.mul_pos (pow_pos g.positive _) g.pos
  unfold price
  linarith only [v,y,a,b]

end Flat

end
end FastLDMI.TS2
