import FastLDMI.Blocking.Gather

/-! Filter, tabulation and bounded concatenation compiled to sparse passes. -/

namespace FastLDMI.Blocking.Sparse
open MM
open Step (fee)

variable {K A B C : Type} [Field K] [DecidableEq K] {n : ℕ}

def screenCode (p : Step K n (A × B) (Option C)) :
    Step K n (A × B × List C) (List C) :=
  ((Step.fst.pair Step.snd.left).via p).opt Step.snd.right
    (Step.snd.push Step.fst.right.right)

theorem screen_value (p : Step K n (A × B) (Option C)) (a : A) (b : B) (L : List C) :
    (screenCode p).val (a,b,L) =
      match p.val (a,b) with | none => L | some x => x::L := by
  rfl

def screen (p : Step K n (A × B) (Option C)) (a : A) (L : List B) :=
  pass (screenCode p) a [] L

theorem screen_spec (p : Step K n (A × B) (Option C)) (a : A) (L : List B) :
    (screen p a L).value = L.filterMap (fun x => p.val (a,x)) ∧
    (screen p a L).cost ≤ (1+(p.size+32)*L.length)*fee n := by
  obtain ⟨e,h⟩ := pass_spec (screenCode p) a [] L
  constructor
  · refine e.trans ?_
    clear e h
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons,List.filterMap_cons,ih,screen_value]
      cases p.val (a,x) <;> rfl
  apply h.trans
  gcongr
  simp only [screenCode,Step.size,Step.push,Step.via,Step.pair,Step.left,Step.right,Step.fst,
    Step.opt,Step.snd,Step.atom,Core.size]
  omega

def stampCode (p : Step K n (A × Fin n) C) :
    Step K n (A × Fin n × (Fin n → C)) (Fin n → C) :=
  Step.snd.right.set Step.snd.left ((Step.fst.pair Step.snd.left).via p)

def stamp (p : Step K n (A × Fin n) C) (a : A) (z : Fin n → C) (L : List (Fin n)) :=
  pass (stampCode p) a z L

theorem stamp_spec (p : Step K n (A × Fin n) C) (a : A) (z : Fin n → C) (L : List (Fin n)) :
    (stamp p a z L).value = (fun i => if i ∈ L then p.val (a,i) else z i) ∧
    (stamp p a z L).cost ≤ (1+(p.size+32)*L.length)*fee n := by
  obtain ⟨e,h⟩ := pass_spec (stampCode p) a z L
  constructor
  · refine e.trans ?_
    clear e h
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldr_cons,ih]
      funext i
      change Function.update (fun i => if i ∈ xs then p.val (a,i) else z i) x (p.val (a,x)) i = _
      by_cases k : i = x
      · subst i; simp
      simp [k]
  apply h.trans
  gcongr
  simp only [stampCode,Step.size,Step.set,Step.via,Step.pair,Step.left,Step.right,Step.fst,
    Step.snd,Step.atom,Core.size]
  omega

def tabulate (p : Step K n (A × Fin n) C) (a : A) (c : C) :=
  let I := every n
  let r := stamp p a (fun _ => c) I.value
  (⟨r.value, I.cost + 1 + 2 + 4 + r.cost⟩ : Result (Fin n → C))

theorem tabulate_spec (p : Step K n (A × Fin n) C) (a : A) (c : C) :
    (tabulate p a c).value = (fun i => p.val (a,i)) ∧
    (tabulate p a c).cost ≤ (3+(p.size+33)*n)*fee n := by
  obtain ⟨e,h⟩ := stamp_spec p a (fun _ => c) (every n).value
  simp only [tabulate,e,every_mem,if_true,true_and]
  have b := every_bound n
  have v := fee_ge n
  simp only [every_length,add_mul,one_mul,mul_assoc] at b h ⊢
  omega

def appendTwo (p : Step K n (A × B) (List C)) :
    Step K n (A × B × List C) (List C) :=
  ((Step.fst.pair Step.snd.left).via p).list Step.snd.right
    (Step.snd.left.push (Step.snd.right.list Step.fst.right.right
      (Step.snd.left.push Step.fst.left.right.right)))

theorem appendTwo_value (p : Step K n (A × B) (List C)) (a : A) (b : B) (L : List C)
    (k : (p.val (a,b)).length ≤ 2) :
    (appendTwo p).val (a,b,L) = p.val (a,b) ++ L := by
  simp only [appendTwo,Step.list,Step.via,Step.pair,Step.left,Step.right,Step.fst,
    Step.snd,Step.atom]
  cases g : p.val (a,b) with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [g] at k; have : ys = [] := List.length_eq_zero_iff.mp (by omega); subst ys; rfl

def pairs (p : Step K n (A × B) (List C)) (a : A) (L : List B) :=
  pass (appendTwo p) a [] L

theorem pairs_spec (p : Step K n (A × B) (List C)) (a : A) (L : List B)
    (h : ∀ x, (p.val (a,x)).length ≤ 2) :
    (pairs p a L).value = L.flatMap (fun x => p.val (a,x)) ∧
    (pairs p a L).value.length ≤ 2*L.length ∧
    (pairs p a L).cost ≤ (1+(p.size+64)*L.length)*fee n := by
  obtain ⟨e,u⟩ := pass_spec (appendTwo p) a [] L
  have v : (pairs p a L).value = L.flatMap (fun x => p.val (a,x)) := by
    refine e.trans ?_
    clear e u
    induction L with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons,List.flatMap_cons,ih,appendTwo_value p a x _ (h x)]
  refine ⟨v,?_,u.trans ?_⟩
  · rw [v]
    clear e u v
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := h x
      omega
  gcongr
  simp only [appendTwo,Step.size,Step.push,Step.via,Step.pair,Step.left,Step.right,Step.fst,
    Step.list,Step.snd,Step.atom,Core.size]
  omega

end FastLDMI.Blocking.Sparse
