import LDMI.MetricCode

/-! Quadratic selection in an arbitrary stored order. The fixed
enumeration order is built by recording each scalar rank once. -/
open Finset
namespace LDMI
open Prog
variable {K W V Γ A : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ} [DecidableEq V]

def Prog.observe {s : A → Prop} {f : Γ → A}
    (p : Prog m a i f) (q : Test m b j s) :
    Test m (max a b) (i+j+2) (fun x => s (f x)) :=
  ⟨_,p.seq q.prog,fun x => q.spec (f x)⟩

def Test.lookup {s : Γ × V → Prop} (p : Test m a i s) (v : Range m V)
    {u : Γ → V} (q : Prog m b j u) (P : Γ → V → Prop) [dec : ∀ x, DecidablePred (P x)]
    (h : ∀ x l, s (x,l) ↔ P x l) :
    Prog m (max b (a+1)) (i+j+90) (fun x => v.sweep.select (P x) (u x)) := by
  letI : DecidablePred (fun z : Γ × V => P z.1 z.2) := fun z => dec _ _
  exact (p.congr (t := fun z => P z.1 z.2) (fun z => h _ _)).select v q

def Test.choose {p s t : Γ → Prop} (z : Test m a i p) [DecidablePred p]
    (l : Test m b j s) (r : Test m d k t) :
    Test m (max a (max b d)) (i+j+k+3) (fun x => if p x then s x else t x) := by
  refine ⟨_,z.ite l.prog r.prog,fun x => ?_⟩
  split <;> first | exact l.spec x | exact r.spec x

namespace Compile
variable (v : Range m V) [Fintype V]

def earliest : Prog m 2 500
    (fun x : Finset V × Mat V Bool × V => v.sweep.first x.1 x.2.1 x.2.2) := by
  let Γ := Finset V × Mat V Bool × V
  let e := arg m ((Γ × V) × V)
  let q := (e.snd.mem v e.fst.fst.fst).imp (e.fst.fst.snd.fst.cell v e.snd e.fst.snd).test.neg
  let pick := ((last m Γ V).mem v (ctx m Γ V).fst).and (q.all v)
  let t := pick.lookup v (arg m Γ).snd.snd
    (fun x i => i ∈ x.1 ∧ ∀ j ∈ x.1, ¬x.2.1 j i) (fun _ _ => Iff.rfl)
  exact t.fit _ _

def fixedOrder (Γ : Type) : Prog m 2 500 (fun _ : Γ => v.sweep.lt) := by
  let ranks := ((last m Γ V).idxOf v).tab v
  let z := arg m (((Γ × (V → ℕ)) × V) × V)
  let r := z.fst.fst.snd
  let body := ((r.get v z.fst.snd).ltN (r.get v z.snd)).flag
  exact (ranks.put ((body.tab v).tab v)).fit _ _

abbrev PairTest (V : Type) := V × Mat V Bool × Mat V Bool × Mat V Bool

def lex : Prog m 2 2200
    (fun x : PairTest V => v.sweep.lex x.2.1 x.2.2.1 x.2.2.2 x.1) := by
  let e := arg m (((Mat V Bool) × V) × V)
  let existsRow := (e.fst.fst.cell v e.fst.snd e.snd).test.any v
  let rows := existsRow.mask v (S := Sweep.rows) (fun _ _ => Sweep.mem_rows.symm)
  let z := arg m (PairTest V)
  let i := ((z.snd.fst.seq rows).pair (z.snd.snd.fst.pair z.fst)).seq (earliest v)
  let y := arg m (PairTest V × V)
  let row := y.fst.snd.fst.get v y.snd
  let r := arg m ((V → Bool) × V)
  let mask := (r.fst.get v r.snd).test.mask v (S := fun p => univ.filter fun j => p j)
    (fun _ _ => by simp)
  let j := ((row.seq mask).pair (y.fst.snd.snd.snd.pair y.fst.fst)).seq (earliest v)
  exact (i.put (y.snd.pair j)).fit _ _

def hitPair : Prog m 2 2500
    (fun x : PairTest V => v.sweep.hitPair x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let e := arg m (PairTest V × V × V)
  let yes := e.fst.snd.fst.cell v e.snd.fst e.snd.snd
  exact ((lex v).put (yes.cond e.snd.yes (no m _ _))).fit _ _

end Compile
end LDMI
