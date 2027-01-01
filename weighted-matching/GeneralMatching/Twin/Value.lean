import GeneralMatching.Twin.Dual

/-!
輸送の保存式を任意の符号付き価格に適用し、二本の弧の合計流量を係数にする。
実数の試験関数は係数の比較、二成分の試験関数は相補性に使う。
-/
namespace GM.Twin
open WM Finset
open Directed (Arc Arcs Price)
noncomputable section

variable {q : ℕ} {d : Objective} {l : Clauses} {p : Price} {x : Arc → ℕ}

def embed {V : Type} [Neg V] (z : ℕ → V) (i : ℕ) :=
  if i % 2 = 0 then z (i/2) else -(z (i/2))

theorem embed_index {V : Type} [Neg V] (z : ℕ → V) (i : Lit) :
    embed z (index i) = signed z i := by
  rcases i with ⟨j,_|_⟩ <;> simp [embed,index,signed] 
  congr 2; omega

theorem embed_diff {V : Type} [AddCommGroup V] (z : ℕ → V) :
    difference (embed z) = fun i => z i+z i := by
  funext i
  simp [difference,embed_index,signed,plus,minus]

theorem embed_eval {V : Type} [AddCommGroup V] (z : ℕ → V) (c : Clause) :
    (embed z (src (left c)) - embed z (dst (left c))) = eval z c ∧
    (embed z (src (right c)) - embed z (dst (right c))) = eval z c := by
  have neg (i) : signed z (flip i) = -signed z i := by
    rcases i with ⟨j,_|_⟩ <;> simp [signed,flip]
  simp only [src,dst,left,right,embed_index,neg,sub_neg_eq_add,eval,add_comm,and_self]

theorem Shape.sum_arcs {V : Type} [AddCommMonoid V]
    (h : Shape q d l) (f : Arc → V) :
    ∑ e ∈ (Twin.arcs l).toFinset, f e = ∑ i ∈ l.toFinset, (f (left i) + f (right i)) := by
  rw [List.sum_toFinset _ h.arcs.nd,Twin.arcs,List.map_append,List.sum_append,List.map_map,
    List.map_map,sum_add_distrib,List.sum_toFinset _ (h.labels.of_map _),
    List.sum_toFinset _ (h.labels.of_map _)]
  rfl

theorem effect_add (d : Objective) (a b : ℕ → ℝ) :
    aim d (fun v => a v+b v) = aim d a + aim d b := by
  induction d with
  | nil => simp [aim,Flow.effect]
  | cons i d ih =>
    change (a i.1+b i.1)*i.2 + aim d (fun v => a v+b v) =
      (a i.1*i.2 + aim d a) + (b i.1*i.2+aim d b)
    rw [ih]; ring

def score (d : Objective) (z : ℕ → Money) : Money :=
  toLex (Directed.revenue d (fun i => ofLex (z i)))

theorem score_add (d : Objective) (z w : ℕ → Money) :
    score d (fun i => z i+w i) = score d z + score d w := by
  rw [score,score,score,←toLex_add]
  apply congrArg toLex
  exact Prod.ext
    (effect_add d (fun i => (ofLex (z i)).1) (fun i => (ofLex (w i)).1))
    (effect_add d (fun i => (ofLex (z i)).2) (fun i => (ofLex (w i)).2))

theorem score_diff (d : Objective) (z : ℕ → Money) :
    score d (difference z) = toLex (Directed.revenue (supply d) (fun i => ofLex (z i))) := by
  exact congrArg toLex (Prod.ext
    (diff_supply d (fun i => (ofLex (z i)).1)).symm
    (diff_supply d (fun i => (ofLex (z i)).2)).symm)

theorem summation (bal : Directed.Bal (supply d) (Twin.arcs l) x) (z : ℕ → Money) :
    ∑ e ∈ (Twin.arcs l).toFinset, x e • (z (src e)-z (dst e)) = score d (difference z) := by
  rw [score_diff,←Param.amount_eq bal,lex_sum]
  exact sum_congr rfl (fun e _ => (lex_nsmul _ _).symm)

theorem Shape.identity (h : Shape q d l) (bal : Directed.Bal (supply d) (Twin.arcs l) x)
    (z : ℕ → ℝ) :
    ∑ i ∈ l.toFinset, (coefficient x i:ℝ) * eval z i = 2 * aim d z := by
  have eq := bal (embed z)
  rw [FlowLP.cost,h.sum_arcs,diff_supply,embed_diff,effect_add] at eq
  rw [two_mul]
  apply Eq.trans _ eq
  refine sum_congr rfl fun i _ => ?_
  rw [coefficient,Nat.cast_add,add_mul,FlowLP.grad,FlowLP.grad,
    (embed_eval z i).1,(embed_eval z i).2]

theorem Shape.test (h : Shape q d l) (bal : Directed.Bal (supply d) (Twin.arcs l) x)
    (z : ℕ → Money) :
    ∑ i ∈ l.toFinset, coefficient x i • eval z i = score d z + score d z := by
  have eq := summation bal (embed z)
  rw [h.sum_arcs,embed_diff,score_add] at eq
  apply Eq.trans _ eq
  refine sum_congr rfl fun i _ => ?_
  rw [coefficient,add_smul,(embed_eval z i).1,(embed_eval z i).2]

theorem Shape.value (h : Shape q d l) (bal : Directed.Bal (supply d) (Twin.arcs l) x)
    (ht : Directed.TightOn (Twin.arcs l) x p) :
    ∑ i ∈ l.toFinset, coefficient x i • toLex (bound i) =
      score d (project p) + score d (project p) := by
  have eq := summation bal (fun i => toLex (p i))
  have edge (e) (he : e ∈ (Twin.arcs l).toFinset) :
      x e • (toLex (p (src e)) - toLex (p (dst e))) = x e • toLex (wt e) := by
    by_cases ne : x e = 0
    · simp [ne]
    · rw [←toLex_sub,ht e (List.mem_toFinset.mp he) ne]
  rw [sum_congr rfl edge,h.sum_arcs,←project_eq,score_add] at eq
  apply Eq.trans _ eq
  exact sum_congr rfl (fun i _ => by rw [coefficient,add_smul]; rfl)


structure Solves (d : Objective) (l : Clauses) (m : Clause → ℕ) (z : ℕ → Money) : Prop where
  valid : Valid l z
  identity : ∀ a : ℕ → ℝ, ∑ i ∈ l.toFinset, (m i:ℝ) * eval a i = 2*aim d a
  optimal : ∀ w, Valid l w → score d z ≤ score d w → score d w = score d z ∧ tight l m w

theorem Solves.tight {m : Clause → ℕ} {z} (h : Solves d l m z) : Twin.tight l m z :=
  (h.optimal _ h.valid le_rfl).2

theorem Solves.move {m : Clause → ℕ} {z w} (h : Solves d l m z)
    (hw : Valid l w) (up : score d z ≤ score d w) : Solves d l m w := by
  have eq := (h.optimal w hw up).1
  refine ⟨hw,h.identity,?_⟩
  rw [eq]
  exact h.optimal

theorem Shape.solves (h : Shape q d l) (bal : Directed.Bal (supply d) (Twin.arcs l) x)
    (feas : Directed.Feasible (Twin.arcs l) p)
    (ht : Directed.TightOn (Twin.arcs l) x p) :
    Solves d l (coefficient x) (project p) := by
  refine ⟨feasible feas,h.identity bal,fun w valid up => ?_⟩
  have le (i) (hi : i ∈ l.toFinset) :=
    nsmul_le_nsmul_right (valid i (List.mem_toFinset.mp hi)) (coefficient x i)
  have cheap := sum_le_sum le
  rw [h.test bal,h.value bal ht] at cheap
  have eq := le_antisymm (twice_le.mp cheap) up
  refine ⟨eq,fun i hi nz => ?_⟩
  exact (valid i hi).eq_or_lt.resolve_right fun lt =>
    (nsmul_lt_nsmul_right nz lt).ne
      ((sum_eq_sum_iff_of_le le).mp (by rw [h.test bal,h.value bal ht,eq]) i (List.mem_toFinset.mpr hi))

end
end GM.Twin
