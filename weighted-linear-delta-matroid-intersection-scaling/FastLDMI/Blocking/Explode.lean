import FastLDMI.Blocking.Rise

/-! Flat map over a sequence of adjacency lists with shared suffixes. -/

namespace FastLDMI.Blocking.Sparse
open MM Forest
open Step (fee)

variable {K A B C X : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem mapInto_spec (p : Step K n (A × B) C) (a : A) (L : List B) (S : List C) :
    (pass (mapCode p) a S L).value = L.map (fun x => p.val (a,x)) ++ S ∧
    (pass (mapCode p) a S L).cost ≤ (1+(p.size+16)*L.length)*fee n := by
  obtain ⟨e,h⟩ := pass_spec (mapCode p) a S L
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

def explode (p : Step K n (A × X) (List B)) (q : Step K n ((A × X) × B) C)
    (a : A) : List X → Result (List C)
  | [] => ⟨[],3⟩
  | x::L =>
    let s := explode p q a L
    let v := p.run (a,x)
    let z := pass (mapCode q) (a,x) s.value v.value
    ⟨z.value,2+2+1+s.cost+2+v.cost+3+z.cost⟩

theorem explode_spec (p : Step K n (A × X) (List B)) (q : Step K n ((A × X) × B) C)
    (a : A) (L : List X) :
    let T := fun x => p.val (a,x)
    (explode p q a L).value = L.flatMap (fun x => (T x).map fun i => q.val ((a,x),i)) ∧
    (explode p q a L).value.length = tally L (fun x => (T x).length) ∧
    (explode p q a L).cost ≤
      (1+(p.size+2)*L.length+(q.size+16)*tally L (fun x => (T x).length))*fee n := by
  have := fee_ge n
  dsimp only
  induction L with
  | nil => simp [explode]; omega
  | cons x L ih =>
    obtain ⟨e,l,h⟩ := ih
    have b := p.cost (a,x)
    obtain ⟨v,c⟩ := mapInto_spec q (a,x) (p.val (a,x)) (explode p q a L).value
    simp only [explode,Step.value,v,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,tally_cons,l]
    refine ⟨by rw [e],trivial,?_⟩
    simp only [mul_add,add_mul,mul_assoc,mul_one,one_mul] at c h ⊢
    omega

end FastLDMI.Blocking.Sparse
