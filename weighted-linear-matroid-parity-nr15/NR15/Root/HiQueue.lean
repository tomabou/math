import NR15.Root.HiGraph

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
variable {X F : Type} [Field F] [DecidableEq F] {G : Graph X} {I : Type*}
  {x : X} {T : I → ℝ} {a : I → X}

def init (G : Graph X) (x : X) : State :=
  (tab (0,0) (G.n x) (fun i => (G.seed x i,i)),G.seed x)

theorem valid (G : Graph X) (x : X) : Ready G x (init G x) := by
  constructor
  · constructor
    · constructor
      · intro i h;simp [init,tab,h]
      · intro i h _;simp only [init,tab,ite_eq_left h];exact .root h
    · intro i h;right;simp [init,tab,h]
    intro i h d;simp [done,init,tab,h] at d
    omega
  intro i h d;simp [done,init,tab,h] at d
  omega

def encode (G : Graph X) (x : X) (s : State) : State :=
  (s.1,Tournament.tree (G.n x) s.2)

def start (G : Graph X) (x : X) : X × State := (x,encode G x (init G x))

theorem Graph.Fast.paid_start (f : G.Fast F) (b : Budget T)
    (l : ∀ i, (2*(G.n (a i)) : ℝ) ≤ T i) :
    Paid F a (fun i => start G (a i)) T := by
  have m : ∀ i, (G.n (a i):ℝ) ≤ T i := fun i => by linarith [l i]
  have t := Fixed.var (X:=X × ℕ) (F:=F)
  have u := f.size.payTab ((Fixed.num 0).pair (.num 0))
    (((t.fst.seq f.base).get t.snd).pair t.snd) a b m
  have z : Paid F a (fun i => Tournament.seed (G.n (a i)) (G.seed (a i))) T :=
    ((Fixed.num 2).times f.size).payTab (.num 0)
      ((t.snd.lt (t.fst.seq f.size)).by_test (.num 0)
        ((t.fst.seq f.base).get (t.snd.dec (t.fst.seq f.size)))) a b
        (fun i => by simpa using l i)
  have p := Fixed.var (X:=((X × Mem ℕ) × ℕ) × Mem ℕ) (F:=F)
  have k := (((p.fst.fst.fst.seq f.size).dec (.num 1)).dec p.fst.snd)
  have q := p.snd.put k (Tournament.fixed_best p.snd k)
  have y := ((Fixed.left.seq f.size).dec (.num 1)).payScan Fixed.right q
    (fun i => (a i,Tournament.seed (G.n (a i)) (G.seed (a i)))) b
    (fun i => (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (m _))
  exact Paid.input.pair (u.pair ((Paid.input.pair z).seq y))

end Search
end NR15.Root.High
