import FastLDMI.Arms.Apply
set_option maxHeartbeats 900000

/-! # Inserting the physical probes and the repeated head columns -/
open Finset LDMI Sum Matrix
open scoped Matrix
namespace FastLDMI.Arms.Emit
open FastLDMI.Micro Polar Polar.Bundle

variable {T G L A V K : Type} [Field K] [DecidableEq K]
    (tt : Axis T) (ll : Axis L) (vv : Axis V)
    {n : ℕ} {f : A × (V → K) → (L → K)}

abbrev Setup (T V L A : Type) := (T → V) × (L → V) × A

def pack (f : A × (V → K) → (L → K)) (x : Setup T V L A × (V → K)) :
    Axes T L → K :=
  Sum.elim (x.2 ∘ x.1.1) (Sum.elim (x.2 ∘ x.1.2.1) (f (x.1.2.2,x.2)))

abbrev Box (T L V A K : Type) := (Setup T V L A × (V → K)) × (L → K)

def item (A K : Type) [Field K] [DecidableEq K] :
    Code K 140 (fun x : Box T L V A K × Axes T L =>
      Sum.elim (x.1.1.2 ∘ x.1.1.1.1)
        (Sum.elim (x.1.1.2 ∘ x.1.1.1.2.1) x.1.2) x.2) := by
  let q := Code.input K (Box T L V A K × Axes T L)
  let v := q.first.first.last
  let p := q.first.first.first
  let l := q.last
  let i := Code.right K (Box T L V A K × Axes T L) T
  let y := Code.right K (Box T L V A K × Axes T L) (L ⊕ L)
  let j := Code.right K ((Box T L V A K × Axes T L) × (L ⊕ L)) L
  let term := (v.fst T).atIdx vv ((p.first.fst T).atIdx tt i)
  let base := ((v.fst (L ⊕ L)).fst L).atIdx vv
    (((p.last.first.fst (L ⊕ L)).fst L).atIdx ll j)
  let endpt := ((q.first.last.fst (L ⊕ L)).fst L).atIdx ll j
  refine Code.asFunction (Code.cap (Code.cases l term (Code.cases y base endpt)) ?_) ?_
  · simp only [Atom.time]; omega
  rintro ⟨x,_|(_|_)⟩ <;> rfl

def program (c : Code K n f) :
    Code K (n+400*(tt.len+ll.len+1)) (pack (T := T) f) := by
  let q := Code.input K (Setup T V L A × (V → K))
  let eval := (q.first.last.last.pair q.last).seq c
  refine Code.cap (Code.bind eval (Code.tab (axis tt ll) (item tt ll vv A K))) ?_
  simp only [Atom.time,axis,Axis.len,Axis.indices,List.length_append,List.length_map]
  omega

variable [Fintype V] [Fintype G] [DecidableEq V] [DecidableEq G]
    {g : V → G} {h : Heads g} {b : L → G}

def endpoint (C : Panel h b K) : Matrix L V K :=
  Matrix.of (fun x => loneV g (b x) (C.column x))

omit [DecidableEq K] in
theorem pack_ok {x : A} {C : Panel h b K} (m : applies f x (endpoint C))
    (j : T → V) :
    applies (pack f) (j,(fun y => (h (b y)).val),x) (Arms.attach j C.pair) := by
  intro v
  ext t
  rcases t with i|(i|i)
  · exact (Star.unit_dot (j i) v).symm
  · change v (h (b i)).val = loneV g (b i) (Star.unitVec K (h (b i))) ⬝ᵥ v
    rw [dot_lone,Star.unit_dot]
    rfl
  exact congrFun (m v) i

omit [Fintype G] [Fintype V] [DecidableEq K] in
theorem head_blank {i : G} (x : Part g i) :
    loneV g i (Star.unitVec K x) = Star.unitVec K x.val := by
  ext v
  by_cases n : g v = i
  · simp only [loneV,dif_pos n,Star.delta,Subtype.ext_iff]
  have e : x.val ≠ v := fun z => n (z ▸ x.property)
  simp only [loneV,dif_neg n,Star.delta,if_neg e]

end FastLDMI.Arms.Emit

