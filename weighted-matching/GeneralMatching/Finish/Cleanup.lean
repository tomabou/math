import GeneralMatching.Finish.Iterate

/-! 最後の増加の反復と完全マッチングの復元を本体に組み込む。 -/
namespace GM.Finish
open WM WM.Machine WM.Machine.Code Finset Search
noncomputable section
variable {G : Network} {F : Tree} {K : Cycles} {y : ℕ → ℝ}
  {J : Graph} {n a k d m Q : ℕ} {w : GM.Edges} {b : Files} {u : Stage} {x : Situation}

namespace Augmenter
variable (a' : Augmenter)

def prepare (z : EndIn) : Job :=
  ((z.1,z.2.1,z.2.2.2.1,Search.record z.1 z.2.2.2.1),z.2.2.1,extract z.2.2.2.2)

def collect (v : Job × Carry) :=
  Restore.materialize v.1.1.1 v.1.1.2.2.2 v.2.2.1 v.2.2.2.2

def result (v : Job) := collect (v,a'.repeatStep v)
def solve (z : EndIn) := a'.result (prepare z)

def init : Code ℝ prepare :=
  let w := arg.snd.snd.snd.fst
  let u := arg.snd.snd.snd.snd
  let b := (arg.fst.pair w).seq Search.P.record
  let x := u.fst.pair (u.snd.fst.pair u.snd.snd.snd.snd.snd)
  (arg.fst.pair (arg.snd.fst.pair (w.pair b))).pair (arg.snd.snd.fst.pair x)
def finish : Code ℝ collect :=
  ((arg.fst.fst.fst.pair arg.fst.fst.snd.snd.snd).pair
    (arg.snd.snd.fst.pair arg.snd.snd.snd.snd)).seq Restore.P.materialize
def all : Code ℝ a'.result := (arg.pair a'.runAll).seq finish
def program : Code ℝ a'.solve := init.seq a'.all

def cost (n : ℕ) := a'.fee n + 33000*square n*2^n + 500

theorem cost_bound (p : Near.Plan) : Growth.Bound p.D p.degree a'.cost := by
  have l := ((((Growth.Bound.log p.D).plus 1).pow 2).times 33000).mul (Chain.pow_bound p.Dpos)
  exact (((a'.growth p).add l).plus 500).cast (by unfold Near.Plan.degree; omega)

theorem init_time (le : w.length ≤ 2^n) :
    init.time (n,m,d,w,u) ≤ 400*square n*2^n+150 := by
  have h := Search.P.record_time n w
  have := Nat.mul_le_mul_left (231*n+115) le
  have := Nat.mul_le_mul_right (2^n) (square_le n)
  unfold init; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *; omega

theorem all_spec (g : Domain n m w b G) (h : Valid n G x d) :
    Minimum G (a'.result ((n,m,w,b),d,x)) ∧
    a'.all.time ((n,m,w,b),d,x) ≤ (a'.fee n+62)*d + 32000*square n*2^n + 85 := by
  obtain ⟨r,t⟩ := a'.runAll_spec g h
  obtain ⟨r',t'⟩ := complete g r
  refine ⟨r',?_⟩
  unfold all finish; scalar_time; omega

theorem cleanup_spec (g : Limits J G w n Q) (h : Tracks n G u k d a) :
    Minimum G (a'.solve (n,J.n,d,w,u)) ∧
    a'.program.time (n,J.n,d,w,u) ≤ (d+1)*a'.cost n := by
  have v := domain g
  obtain ⟨r,t⟩ := a'.all_spec v (extract_spec h)
  refine ⟨r,?_⟩
  have := init_time (m:=J.n) (d:=d) (u:=u) v.bound
  unfold program; rw [time_seq]; dsimp only [prepare]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d]
  unfold cost
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

def cleanup : Cleanup := ⟨a'.solve,a'.program,a'.cost,a'.cost_bound,fun g h => a'.cleanup_spec g h⟩

end Augmenter
end
end GM.Finish

