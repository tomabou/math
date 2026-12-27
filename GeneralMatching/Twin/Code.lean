import GeneralMatching.Twin.Value

/-! 二点への展開、価格の射影、乗数を読むコード。 -/
namespace GM.Twin
open WM WM.Machine WM.Machine.Code
open Directed (Arc Arcs Weight Price Solution)
noncomputable section

abbrev Task := ℕ × ℕ × Objective × Clauses
abbrev Result := (ℕ × ℕ) × Solution

def solve (t : Near.Plan) (i : Task) : Result :=
  ((i.1,2*i.2.1), Directed.program t
    (i.1,2*i.2.1,supply i.2.2.1,arcs i.2.2.2))

def price (a : Result) := Directed.price a.1.1 a.1.2 a.2
def read (a : Result) (i : Clause) :=
  Directed.read a.1.1 a.1.2 a.2.1 (left i) + Directed.read a.1.1 a.1.2 a.2.1 (right i)

namespace P
def index : Code ℝ Twin.index :=
  ((nat 2).binary arg.fst .mulI).binary (branch arg.snd (atom .oneI) (atom .zeroI)) .plusI
def flip : Code ℝ Twin.flip := arg.fst.pair (arg.snd.unary .negB)

def left : Code ℝ Twin.left :=
  ((nat 2).binary arg.fst .mulI).pair
    ((arg.snd.fst.seq index).pair
      (((arg.snd.snd.fst.seq flip).seq index).pair arg.snd.snd.snd))
def right : Code ℝ Twin.right :=
  (((nat 2).binary arg.fst .mulI).binary (atom .oneI) .plusI).pair
    ((arg.snd.snd.fst.seq index).pair
      (((arg.snd.fst.seq flip).seq index).pair arg.snd.snd.snd))

def arcs : Code ℝ Twin.arcs :=
  (arg.map (arg.snd.seq left)).append (arg.map (arg.snd.seq right))

def ledger : Code ℝ Twin.ledger :=
  arg.map (((arg.snd.fst.pair (atom (.flag false))).seq index).pair
    (((arg.snd.fst.pair (atom (.flag true))).seq index).pair arg.snd.snd))

def solve (t : Near.Plan) : Code ℝ (Twin.solve t) :=
  let q := (nat 2).binary arg.snd.fst .mulI
  (arg.fst.pair q).pair
    ((arg.fst.pair (q.pair (((arg.snd.snd.fst.seq ledger).seq GM.P.charges).pair
      (arg.snd.snd.snd.seq arcs)))).seq (Directed.P.program t))

def halves : Code ℝ GM.halves :=
  (arg.fst.binary ((atom .one).binary (atom .one) .plus)
    (.quotient (div_zero (G₀:=ℝ)))).pair
  (arg.snd.binary ((atom .one).binary (atom .one) .plus) (.quotient (div_zero (G₀:=ℝ)))) |>.castFun
    (by intro w; simp [GM.halves,one_add_one_eq_two])

def look : Code ℝ (fun i : Result × ℕ => raw (Twin.price i.1) i.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.pair
    ((arg.snd.pair (atom (.flag false))).seq index))).seq Directed.P.price
  let b := (arg.fst.fst.pair (arg.fst.snd.pair
    ((arg.snd.pair (atom (.flag true))).seq index))).seq Directed.P.price
  ((a.pair b).seq Directed.PairCode.sub).seq halves

def read : Code ℝ (fun i : Result × Clause => Twin.read i.1 i.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.seq left))).seq Directed.P.read).binary
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.seq right))).seq Directed.P.read) .plus

theorem index_time (s : Lit) : index.time s ≤ 30 := by
  unfold index; scalar_time; rw [nat_time]; split <;> omega

theorem left_time (i : Clause) : left.time i ≤ 145 := by
  have := index_time (lhs i)
  have := index_time (Twin.flip (rhs i))
  unfold lhs rhs at *
  unfold left flip
  scalar_time; simp only [nat_time,Twin.flip] at *; omega

theorem right_time (i : Clause) : right.time i ≤ 145 := by
  have := index_time (rhs i)
  have := index_time (Twin.flip (lhs i))
  unfold lhs rhs at *
  unfold right flip
  scalar_time; simp only [nat_time,Twin.flip] at *; omega

theorem arcs_time (l : Clauses) : arcs.time l ≤ 445*l.length+30 := by
  have h := map_le (W:=ℝ) (Γ:=Clauses) arg (arg.snd.seq left) l 155
    (fun i _ => by have := left_time i; scalar_time; omega)
  have k := map_le (W:=ℝ) (Γ:=Clauses) arg (arg.snd.seq right) l 155
    (fun i _ => by have := right_time i; scalar_time; omega)
  unfold arcs
  apply le_trans (append_le _ _ _)
  simp only [arg,time_atom,Op.steps,List.length_map] at *
  omega

theorem ledger_time (d : Objective) : ledger.time d ≤ 155*d.length+10 := by
  unfold ledger
  apply le_trans (map_le _ _ _ 110 ?_)
  · scalar_time; omega
  · intro i _
    have := index_time (i.1,false)
    have := index_time (i.1,true)
    scalar_time; omega

theorem read_time (s : Result) (i : Clause) : read.time (s,i) ≤ 604*s.1.1+1100 := by
  have := left_time i
  have := right_time i
  have := Directed.P.read_time s.1.1 s.1.2 s.2.1 (Twin.left i)
  have := Directed.P.read_time s.1.1 s.1.2 s.2.1 (Twin.right i)
  unfold read
  simp only [Prod.mk.eta] at *
  scalar_time; omega

theorem look_time (s : Result) (i : ℕ) : look.time (s,i) ≤ 2200*(s.1.1+1)^2+250 := by
  have := index_time (i,false)
  have := index_time (i,true)
  have := Directed.P.price_time s.1.1 s.1.2 s.2 (Twin.index (i,false))
  have := Directed.P.price_time s.1.1 s.1.2 s.2 (Twin.index (i,true))
  have := Directed.PairCode.sub_time
    (Twin.price s (Twin.index (i,false))) (Twin.price s (Twin.index (i,true)))
  unfold Twin.price at *
  unfold look halves
  simp only [Prod.mk.eta] at *
  scalar_time; rw [time_castFun]; scalar_time; omega

end P

def cost (t : Near.Plan) (n : ℕ) := Directed.total t n + 1000*2^n+300

theorem cost_bound (t : Near.Plan) : Growth.Bound t.D t.degree (cost t) :=
  (((Directed.total_bound t).add ((Chain.pow_bound t.Dpos).times 1000)).plus 300).cast
    (by unfold Near.Plan.degree; omega)

structure Answer (q : ℕ) (d : Objective) (l : Clauses) (a : Result) : Prop where
  solves : ∃ m, Solves d l m (project (price a)) ∧ ∀ i ∈ l, read a i = m i
  canonical : Param.Responsive (2*q) (supply d) (arcs l) (price a)

theorem solve_spec {q n : ℕ} {t : Near.Plan} {d : Objective} {l : Clauses}
    (good : Near.Good t n) (big : 4*Directed.room (2*q) ≤ 2^n) (h : Shape q d l) :
    Answer q d l (solve t (n,q,d,l)) ∧ (P.solve t).time (n,q,d,l) ≤ cost t n := by
  obtain ⟨⟨x,opt⟩,fee⟩ := Directed.program_spec good big h.ready
  refine ⟨⟨⟨coefficient x,h.solves opt.best.bal opt.canon.feasible opt.canon.tight,?_⟩,
    h.ready,x,opt.best,opt.canon⟩,?_⟩
  · intro i hi
    simp only [read,solve,opt.flow _ (left_mem hi),opt.flow _ (right_mem hi),
      coefficient,Nat.cast_add]
  · have hd := P.ledger_time d
    have hl := P.arcs_time l
    have hp := GM.P.charges_time (ledger d)
    have := h.size
    have := h.count
    unfold Directed.room at big
    rw [ledger,List.length_map] at hp
    unfold P.solve cost
    scalar_time
    simp only [nat_time,supply,ledger] at *
    omega

end
end GM.Twin
