import GeneralMatching.Directed.Code
import Mathlib.Algebra.Order.Monoid.Prod

/-! 残余弧の構成。費用と価格の順序には数学上の辞書式順序を用いる。
実行時には ℝ の対を用い、各成分を個別に読み書きする。 -/
namespace GM.Directed
open WM
open WM.Flow (Changes effect)
open FlowLP (LexDual Prices grad)
open Finset
noncomputable section

abbrev Weight := ℝ × ℝ
abbrev Price := ℕ → Weight
def Feasible (l : Arcs) (p : Price) :=
  ∀ i ∈ l, toLex (p (src i)) - toLex (p (dst i)) ≤ toLex (wt i)

def TightOn (l : Arcs) (x : Arc → ℕ) (p : Price) :=
  ∀ i ∈ l, x i ≠ 0 → p (src i) - p (dst i) = wt i

structure Canonical (q : ℕ) (l : Arcs) (x : Arc → ℕ) (p : Price) : Prop where
  feasible : Feasible l p
  tight : TightOn l x p
  nonpos : ∀ v < q, toLex (p v) ≤ 0
  greatest : ∀ r, Feasible l r → TightOn l x r → (∀ v < q, toLex (r v) ≤ 0) →
    ∀ v < q, toLex (r v) ≤ toLex (p v)

def fwd (e : Arc) : Arc := (2*number e,src e,dst e,wt e)
def rev (e : Arc) : Arc := (2*number e+1,dst e,src e,0-wt e)
def exitArc (q v : ℕ) : Arc := (2*q+v,v,q,0)
def extra (q : ℕ) := (List.range q).map (exitArc q)
def net (q : ℕ) (l : Arcs) (use : Arc → Bool) :=
  (l.map fwd ++ (l.filter use).map rev) ++ extra q
def supplies (q : ℕ) : Changes := (List.range q).map (fun i => (i,1)) ++ [(q,0-(q:ℝ))]
def room (q : ℕ) := 3*q+1

variable {q : ℕ} {d : Changes} {l : Arcs} {e f : Arc}
  {x : Arc → ℕ} {z : Price} {use : Arc → Bool}

theorem as_prices (hp : Feasible l z) :
    Prices src dst l.toFinset first second (fun v => (z v).1) (fun v => (z v).2) := by
  have le i hi : grad src dst (fun v => (z v).1) i < first i ∨
      grad src dst (fun v => (z v).1) i = first i ∧ grad src dst (fun v => (z v).2) i ≤ second i :=
    Prod.Lex.le_iff.mp (hp i (List.mem_toFinset.mp hi))
  exact ⟨fun i hi => (le i hi).elim LT.lt.le (fun h => h.1.le),
    fun i hi eq => ((le i hi).resolve_left (not_lt_of_ge eq.ge)).2⟩

theorem as_dual (hp : Feasible l z) (ht : TightOn l x z) :
    LexDual src dst l.toFinset first second x (fun i => (z i).1) (fun i => (z i).2) := by
  have h := as_prices hp
  exact ⟨⟨h.first,fun i hi hn => congrArg Prod.fst (ht i (List.mem_toFinset.mp hi) hn)⟩,
    ⟨fun i hi => h.second i (mem_filter.mp hi).1 (mem_filter.mp hi).2,
      fun i hi hn => congrArg Prod.snd (ht i (List.mem_toFinset.mp (mem_filter.mp hi).1) hn)⟩⟩

theorem price_exists (opt : Best d l x) : ∃ p, Feasible l p ∧ TightOn l x p := by
  obtain ⟨p,r,h⟩ := opt.price
  refine ⟨fun v => (p v,r v),fun i hi => ?_,fun i hi hn => ?_⟩
  · have he := List.mem_toFinset.mpr hi
    apply Prod.Lex.le_iff.mpr
    rcases (h.first.le i he).lt_or_eq with lt|eq
    · exact .inl lt
    · exact .inr ⟨eq,h.prices.second i he eq⟩
  · have he := List.mem_toFinset.mpr hi
    exact Prod.ext (h.first.eq i he hn) (h.second.eq i (h.first.support i he hn) hn)

theorem mem_net :
    e ∈ net q l use ↔ (∃ i ∈ l, fwd i = e) ∨
      (∃ i ∈ l, use i = true ∧ rev i = e) ∨ (∃ v < q, exitArc q v = e) := by
  simp only [net,extra,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
    and_assoc,or_assoc]

theorem Shape.net_shape (h : Shape q l) (use : Arc → Bool) : Shape (room q) (net q l use) := by
  refine ⟨?_,?_,?_⟩
  · have h₁ := List.Nodup.map_on (f:=number ∘ fwd) (fun i hi j hj eq =>
      List.inj_on_of_nodup_map h.numbered hi hj (by
        change 2*number i = 2*number j at eq; omega)) h.nd
    have h₂ := List.Nodup.map_on (f:=number ∘ rev) (fun i hi j hj eq =>
      List.inj_on_of_nodup_map h.numbered (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1
        (by change 2*number i+1=2*number j+1 at eq; omega)) (h.nd.filter use)
    have h₃ := List.Nodup.map (f:=number ∘ exitArc q)
      (fun i j eq => by change 2*q+i=2*q+j at eq; omega) (List.nodup_range (n:=q))
    rw [net,extra,List.map_append,List.map_append,List.map_map,List.map_map,List.map_map]
    apply List.Nodup.append (h₁.append h₂ ?_) h₃
    · intro i hi hj
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
      rcases List.mem_append.mp hi with ha|ha
      · obtain ⟨e,he,eq⟩ := List.mem_map.mp ha
        change 2*number e=2*q+v at eq
        have := (h.bounds e he).1
        omega
      · obtain ⟨e,he,eq⟩ := List.mem_map.mp ha
        change 2*number e+1=2*q+v at eq
        have := (h.bounds e (List.mem_filter.mp he).1).1
        omega
    · intro i hi hj
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨f,_,eq⟩ := List.mem_map.mp hj
      change 2*number f+1=2*number e at eq
      omega
  · intro i hi
    unfold room
    rcases mem_net.mp hi with ⟨e,he,rfl⟩|⟨e,he,_,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨n,s,t,ne⟩ := h.bounds e he
      change 2*number e < _ ∧ src e < _ ∧ dst e < _ ∧ src e ≠ dst e
      omega
    · obtain ⟨n,s,t,ne⟩ := h.bounds e he
      change 2*number e+1 < _ ∧ dst e < _ ∧ src e < _ ∧ dst e ≠ src e
      omega
    · change 2*q+v < _ ∧ v < _ ∧ q < _ ∧ v ≠ q
      omega
  · simp only [net,room,extra,List.length_append,List.length_map,List.length_range]
    have := h.count
    have := List.length_filter_le use l
    omega

theorem Shape.original (h : Shape q l) (hi : e ∈ l) :
    dst (fwd e) < q ∧ dst (rev e) < q :=
  ⟨(h.bounds e hi).2.2.1,(h.bounds e hi).2.1⟩

theorem shape_split (h : Shape q l) (use : Arc → Bool) (f : Arc → ℝ) :
    ∑ e ∈ (net q l use).toFinset, f e =
      (∑ i ∈ l.toFinset, f (fwd i)) + (∑ i ∈ (l.filter use).toFinset, f (rev i)) +
        ∑ v ∈ range q, f (exitArc q v) := by
  rw [List.sum_toFinset _ (h.net_shape use).nd,List.sum_toFinset _ h.nd,
    List.sum_toFinset _ (h.nd.filter _),← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  simp only [net,extra,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem supply_sum (q : ℕ) (p : ℕ → ℝ) :
    demand (supplies q) p = ∑ v ∈ range q, (p v-p q) := by
  rw [demand,supplies,Flow.effect_append,sum_sub_distrib,sum_const,Finset.card_range,nsmul_eq_mul,
    ← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  simp [Flow.effect,Function.comp_def]
  ring

end
end GM.Directed
