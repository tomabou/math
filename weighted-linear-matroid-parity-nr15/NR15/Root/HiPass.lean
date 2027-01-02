import NR15.Root.HiQueue

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
variable {X F : Type} [Field F] [DecidableEq F] {G : Graph X} {I : Type*}
  {x : I → X} {T : I → ℝ} {s : I → State} {u k : I → ℕ}

def width (G : Graph X) (x : X) := logFactor (2*G.n x)

theorem width_pos (G : Graph X) (x : X) : (1:ℝ) ≤ width G x :=
  Nat.one_le_cast.mpr (logFactor_pos _)

theorem Graph.Fast.pay_relax (f : G.Fast F)
    (ok : ∀ i, G.OK (x i)) (hu : ∀ i, u i < G.n (x i)) (hk : ∀ i, k i < G.deg (x i) (u i)) :
    Paid F (fun i => (((x i,u i),k i),encode G (x i) (s i)))
      (fun i => encode G (x i) (relax G (x i) (u i) (k i) (s i))) (fun i => width G (x i)) := by
  let a := fun i => (((x i,u i),k i),encode G (x i) (s i))
  have b : Budget (fun i => (width G (x i):ℝ)) := fun i => width_pos .. 
  have p := Fixed.var (X:=((X × ℕ) × ℕ) × State) (F:=F)
  have v := p.fst.seq f.destination
  have y := p.snd.fst.get p.fst.fst.snd
  have m := y.fst.dec (p.fst.seq f.price)
  have d := (p.snd.fst.get v).fst.lt m
  have q := Tournament.paid_edit b ((p.fst.fst.fst.seq f.size).paid a b)
    (p.snd.snd.paid a b) (v.paid a b) (m.paid a b) (fun _ => le_rfl)
  have e := ((d.pair p.snd).pair (p.snd.fst.put v (m.pair y.snd))).paid a b
  have z := Fixed.var (X:=((Bool × State) × Labels) × Mem ℕ) (F:=F)
  apply ((e.pair q).thenFixed (z.fst.fst.fst.branch (z.fst.snd.pair z.snd)
    z.fst.fst.snd) b).congr
  intro i
  by_cases e : ((s i).1 (G.dst (x i) (u i) (k i))).1 < ((s i).1 (u i)).1 - G.fee (x i) (u i) (k i)
  · simp [a,encode,relax,e,Tournament.change (Tournament.good _ _) (ok i _ (hu i) _ (hk i))]
  simp [a,encode,relax,e]

def priceOf (G : Graph X) (x : X) (u : ℕ) := (G.deg x u+1) * width G x

theorem fee_width (G : Graph X) (x : X) (u : ℕ) : (width G x:ℝ) ≤ priceOf G x u := by
  exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Graph.Fast.pay_run (f : G.Fast F)
    (ok : ∀ i, G.OK (x i)) (hu : ∀ i, u i < G.n (x i)) :
    Paid F (fun i => ((x i,u i),encode G (x i) (s i)))
      (fun i => encode G (x i) (run G (x i) (u i) (s i) (G.deg (x i) (u i))))
      (fun i => priceOf G (x i) (u i)) := by
  let a := fun i => ((x i,u i),encode G (x i) (s i))
  let n := fun i => G.deg (x i) (u i)
  let w := fun i j => encode G (x i) (run G (x i) (u i) (s i) j)
  let T := fun i => (priceOf G (x i) (u i):ℝ)
  have b : Budget T := fun i => (width_pos ..).trans (fee_width ..)
  have p := Fixed.var (X:=(X × ℕ) × State) (F:=F)
  have q := Tournament.paid_edit b ((p.fst.fst.seq f.size).paid a b)
    (p.snd.snd.paid a b) (p.fst.snd.paid a b) ((Fixed.num 0).paid a b)
    (fun _ => fee_width ..)
  apply Paid.loop (n:=n) (s:=w) b (U:=fun i => width G (x i))
    (fun i => width_pos ..) 1 _ ((p.fst.seq f.degree).paid a b)
  · apply ((p.snd.fst.paid a b).pair q).congr
    intro i
    simp only [a,w,run,scan,encode,Tournament.change (Tournament.good _ _) (hu i)]
  · have t := Fixed.var (X:=(((X × ℕ) × State) × ℕ) × State) (F:=F)
    exact ((t.fst.fst.fst.pair t.fst.snd).pair t.snd).paid
      (fun j : Tick n => ((a j.1,j.2.val),w j.1 j.2.val)) (fun _ => width_pos ..) |>.seq
      (f.pay_relax (s:=fun j : Tick n => run G (x j.1) (u j.1) (s j.1) j.2.val)
        (fun j => ok j.1) (fun j => hu j.1) (fun j => j.2.isLt))
  intro i
  simp only [n,T,priceOf,Nat.cast_one,one_mul]
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

end Search
end NR15.Root.High
