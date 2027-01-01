import FastLDMI.TS2.Stitch.Deploy

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Stitch
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
open Numeric.Dispatch Scaling
open Recursive (Labels Space Answer PairTable)
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {p : Plant.Code} {s : Tied.Source K} {q : Rates.Factory}
  {A : PairTable m K} {w : Fin m → ℕ} {α : Labels m → K}
  {x : Recursive.Result m K} {y : Store (Space m) K}
  {P : Matrix (Space m) (Space m) K} {j : ℤ}

theorem deterministic (s : Tied.Source K) (m : ℕ) :
    Task.Deterministic (Recursive.compile (s.solver m)) :=
  @Task.Deterministic.seq _ _ _
    ((Recursive.exec Recursive.front).seq (s.solver m)) (Recursive.exec Recursive.back)
    (@Task.Deterministic.seq _ _ _ (Recursive.exec Recursive.front) (s.solver m)
      (Recursive.unique _) (s.det m)) (Recursive.unique _)

/-- The default is used only for the total denotation. All uses below
have a finite execution witness from the smaller-dimension logger. -/
def empty (K : Type) [Field K] (m : ℕ) : Recursive.Answer m K :=
  (⟨⟨id,0,0⟩,fun _ => .point⟩,0,0)

abbrev Close (m : ℕ) (K : Type) :=
  (Labels m → K) → Recursive.Answer m K → Pulse (Fin (16*m+8) → Finset (Labels m))

def query (r : Recursive.Solver m K) (d : r.Deterministic) (finish : Close m K) :
    Oracle.Ask m (16*m+8) K :=
  fun A α w => do
    let t ← Pulse.join A w
    let u ← Pulse.call r d t (empty K m)
    finish α u

def answers (p : Plant.Code) (q : Rates.Factory) (s : Tied.Source K)
    (N : ℕ) : Rates.Calls K :=
  fun m => query (Recursive.compile (s.solver m)) (deterministic s m) (deploy p q N)

theorem relay {R S Y Z : Type} (start : R × S → Pulse Y) (finish : Y → Pulse Z)
    {r : R} {s : S} (y : Y) {G : Z → Prop} {i k t : ℕ}
    (w : (start (r,s)).Ensures (· = y) i) (z : (finish y).Ensures G k)
    (l : 5+(i+1+k) ≤ t) :
    (do
      let p ← Pulse.join r s
      let j ← start p
      finish j).Ensures G t := by
  refine Pulse.after_le (n:=4) le_rfl l ?_
  exact Pulse.fixed w.1 w.2 z

theorem invoice {a b t z u : ℕ} (m : ℕ) :
    5+(1+(a+b)+1+(t+z+u+100*(m+1)+18)) ≤ a+b+t+z+u+1000000*(m+1)^2 := by
  have e : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  omega

theorem query_ok {r : Recursive.Solver m K} (d : r.Deterministic)
    (finish : Close m K) (s : Recursive.Supply r N i)
    (e : ∀ {A : PairTable m K} {w : Fin m → ℕ} {x : Recursive.Result m K},
      Recursive.Valid A w x → Recursive.Legal A → ∀ α,
      (finish α (x.tree,x.gauge,x.scalar)).Ensures (Oracle.Offers A α w) k)
    (h : a ≤ N) (b : 5+(1+i+1+k) ≤ u) :
    Oracle.Valid (query r d finish) a u (Oracle.all m) := by
  constructor
  intro A n α w _ v
  obtain ⟨⟨y,g,j⟩,t,J,p⟩ := s.run n w (fun l => (v l).trans h)
  have f := Pulse.call_under (p:=r) (x:=(A,w)) d (empty K m) t
  exact relay (fun a => Pulse.call r d a (empty K m)) (finish α) (r:=A) (s:=w)
    (y,g,j) f (e p n α) b

end
end FastLDMI.TS2.Stitch
