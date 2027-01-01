import FastLDMI.Blocking.Step

/-!
List folds, and an early terminating probe. The probe charges at most
the number of rejected entries plus one. No handle for applying a free
predicate occurs in either interpreter.
-/

namespace FastLDMI.Blocking.Sparse
open MM

variable {K A B C : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem fee_ge (n : ℕ) : 40 ≤ Step.fee n := by
  have h := price_pos n
  unfold Step.fee Core.fee
  omega

def pass (p : Step K n (A × B × C) C) (a : A) (z : C) : List B → Result C
  | [] => ⟨z,1+1+1⟩
  | x::xs =>
    let r := pass p a z xs
    let y := p.run (a,x,r.value)
    ⟨y.value,1+1+2+1+r.cost+4+y.cost⟩

theorem pass_spec (p : Step K n (A × B × C) C) (a : A) (z : C) (L : List B) :
    (pass p a z L).value = L.foldr (fun x c => p.val (a,x,c)) z ∧
    (pass p a z L).cost ≤ (1+(p.size+1)*L.length)*Step.fee n := by
  have le := fee_ge n
  induction L with
  | nil => exact ⟨rfl,by simp [pass]; omega⟩
  | cons x xs ih =>
    have h := p.cost (a,x,(pass p a z xs).value)
    simp only [pass,Step.value,List.foldr_cons,List.length_cons,mul_add,mul_one,add_mul]
    simp only [add_mul] at ih
    exact ⟨by rw [ih.1],by omega⟩

def mapCode (p : Step K n (A × B) C) : Step K n (A × B × List C) (List C) :=
  ((Step.fst.pair Step.snd.left).via p).push Step.snd.right

def collect (p : Step K n (A × B) C) (a : A) (L : List B) :=
  pass (mapCode p) a [] L

theorem collect_spec (p : Step K n (A × B) C) (a : A) (L : List B) :
    (collect p a L).value = L.map (fun x => p.val (a,x)) ∧
    (collect p a L).cost ≤ (1+(p.size+16)*L.length)*Step.fee n := by
  obtain ⟨e,h⟩ := pass_spec (mapCode p) a [] L
  constructor
  · refine e.trans ?_
    clear e h
    induction L with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons,List.map_cons,ih]; rfl
  apply h.trans
  gcongr
  simp only [mapCode,Step.size,Step.push,Step.via,Step.pair,Step.left,Step.right,Step.fst,
    Step.snd,Step.atom,Core.size]
  omega

def misses (p : B → Bool) (L : List B) := L.takeWhile fun x => !p x

theorem misses_sub (p : B → Bool) (L : List B) : (misses p L).Sublist L :=
  List.takeWhile_sublist _

theorem missed {p : B → Bool} {L : List B} {x : B} (hx : x ∈ misses p L) : p x = false := by
  induction L with
  | nil => simp [misses] at hx
  | cons e L ih =>
    cases u : p e with
    | true => simp [misses,u] at hx
    | false =>
      simp only [misses,List.takeWhile_cons,u,Bool.not_false,if_true,List.mem_cons] at hx
      exact hx.elim (fun h => h.symm ▸ u) ih

def probe (p : Step K n (A × B) Bool) (a : A) : List B → Result (Option B)
  | [] => ⟨none,1+1+1⟩
  | x::xs =>
    let t := p.run (a,x)
    if t.value then ⟨some x,2+2+2+t.cost+1+2⟩ else
      let r := probe p a xs
      ⟨r.value,2+2+2+t.cost+1+1+r.cost⟩

theorem probe_spec (p : Step K n (A × B) Bool) (a : A) (L : List B) :
    let f := fun x => p.val (a,x)
    (probe p a L).value = L.find? f ∧
    (probe p a L).cost ≤ (p.size+1) * (1+(misses f L).length) * Step.fee n := by
  have le := fee_ge n
  dsimp only
  induction L with
  | nil => simp [probe,misses,add_mul]; omega
  | cons x xs ih =>
    have h := p.cost (a,x)
    cases e : p.val (a,x) with
    | true =>
      simp [probe,Step.value,e,misses,add_mul]
      omega
    | false =>
      simp only [probe,Step.value,e,Bool.false_eq_true,if_false,List.find?_cons,misses,
        List.takeWhile_cons,Bool.not_false,if_true,List.length_cons]
      simp only [misses] at ih
      rw [← add_assoc 1 _ 1,mul_add,mul_one,add_mul,add_mul p.size 1 (Step.fee n)]
      exact ⟨ih.1,by omega⟩

end FastLDMI.Blocking.Sparse
