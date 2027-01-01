import FastLDMI.Blocking.Rows

/-!
Charged implementation of the two pivot searches on an edge. The
two lists are scanned separately and never concatenated. The direct
scan always starts in the shorter column.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Sparse.Step MM

abbrev Mat (K : Type) (n : ℕ) := Fin n → Fin n → K
abbrev Cols (n : ℕ) := Columns (Fin n) (Fin n)
abbrev Row (K : Type) (n : ℕ) := Mat K n × Fin n × Fin n × Fin n

variable {n : ℕ} {K E : Type} [Field K] [DecidableEq K]

def determinant (B : Step K n E (Mat K n)) (i j x y : Step K n E (Fin n)) :=
  (((B.get i).get x).times ((B.get j).get y)).minus
    (((B.get i).get y).times ((B.get j).get x))

theorem determinant_value (B : Step K n E (Mat K n)) (i j x y : Step K n E (Fin n))
    (v : E) : (determinant B i j x y).val v =
    minor (B.val v) (i.val v) (j.val v) (x.val v) (y.val v) := rfl

def sepCode : Step K n (Row K n × Fin n) Bool :=
  (determinant fst.left fst.right.right.right snd fst.right.left fst.right.right.left).nz

theorem sep_value (B : Mat K n) (i j x y : Fin n) :
    sepCode.val ((B,x,y,i),j) = sep B x y i j := by
  change (!decide (minor B i j x y = 0)) = decide (minor B i j x y ≠ 0)
  simp

theorem sep_size : (sepCode (K := K) (n := n)).size ≤ 200 := by
  simp only [sepCode,determinant,nz,zeroTest,neg,Step.get,Step.left,Step.right,times,minus,
    via,pair,fst,snd,atom,size,Core.size]
  decide

def seek (B : Mat K n) (i x y : Fin n) (L : List (Fin n)) :=
  probe sepCode (B,x,y,i) L

theorem seek_spec (B : Mat K n) (i x y : Fin n) (L : List (Fin n)) :
    (seek B i x y L).value = L.find? (sep B x y i) ∧
    (seek B i x y L).cost ≤ 201*(1+(misses (sep B x y i) L).length)*fee n := by
  have e := probe_spec sepCode (B,x,y,i) L
  dsimp only at e
  simp only [sep_value] at e
  refine ⟨e.1,e.2.trans ?_⟩
  gcongr
  have := sep_size (K := K) (n := n)
  omega

def inspect (B : Mat K n) (x y : Fin n) (U V : List (Fin n)) : Result (Pair (Fin n)) :=
  match U with
  | [] => match V with
    | [] => ⟨none,2+2+1⟩
    | j::_ => ⟨some (j,none),2+2+1+1+2+2⟩
  | i::_ =>
    let a := seek B i x y U
    let b := seek B i x y V
    ⟨some (i,a.value.or b.value),2+1+6+1+a.cost+1+b.cost+2+1+2+2⟩

variable {A : Fin n → Prop} {B : Mat K n} {C : Cols n}

theorem inspect_spec (h : Indexed A B C) (x y : Fin n) :
    let r := inspect B x y (C x).2 (C y).2
    r.value = direct B C x y ∧ r.cost ≤ 410*(1+(C x).1)*fee n := by
  have f := fee_ge n
  dsimp only [inspect,direct]
  cases u : (C x).2 with
  | nil =>
    cases (C y).2 <;> exact ⟨rfl,by simp only [mul_add,mul_one,add_mul]; omega⟩
  | cons i L =>
    obtain ⟨va,ca⟩ := seek_spec B i x y (i::L)
    obtain ⟨vb,cb⟩ := seek_spec B i x y (C y).2
    have e : (C x).2.head? = some i := by rw [u]; rfl
    have le := misses_short h e y
    have lt := (misses_sub (sep B x y i) (i::L)).length_le
    rw [← h.length] at le
    rw [← u,← h.length] at lt
    rw [u] at lt
    have ca' : (seek B i x y (i::L)).cost ≤ 201*(1+(C x).1)*fee n :=
      ca.trans (by gcongr)
    have cb' : (seek B i x y (C y).2).cost ≤ 201*(1+(C x).1)*fee n :=
      cb.trans (by gcongr)
    simp only [List.head?_cons,List.find?_append,va,vb]
    exact ⟨trivial,by simp only [mul_add,mul_one,add_mul,mul_assoc] at ca' cb' ⊢; omega⟩

def pivotsRun (B : Mat K n) (C : Cols n) (x y : Fin n) : Result (Pair (Fin n)) :=
  let a := lookup C x
  let b := lookup C y
  let u := if a.value.1 ≤ b.value.1 then inspect B x y a.value.2 b.value.2
    else inspect B y x b.value.2 a.value.2
  ⟨u.value,a.cost+1+b.cost+1+2+2+2+1+u.cost⟩

theorem pivotsRun_spec (h : Indexed A B C) (x y : Fin n) :
    let r := pivotsRun B C x y
    r.value = pivots B C x y ∧ r.cost ≤ 420*(1+min (C x).1 (C y).1)*fee n := by
  have c (x : Fin n) : (lookup C x).cost ≤ fee n :=
    (lookup_le C x).trans (by unfold fee Core.fee; have := price_le n; omega)
  have a := c x
  have b := c y
  have f := fee_ge n
  have v (x : Fin n) : (lookup C x).value = C x := rfl
  simp only [pivotsRun,v,pivots]
  split
  · rename_i e
    rw [min_eq_left e]
    obtain ⟨eq,le⟩ := inspect_spec h x y
    exact ⟨eq,by simp only [mul_add,mul_one,add_mul,mul_assoc] at le ⊢; omega⟩
  · rename_i e
    rw [min_eq_right (le_of_not_ge e)]
    obtain ⟨eq,le⟩ := inspect_spec h y x
    exact ⟨eq,by simp only [mul_add,mul_one,add_mul,mul_assoc] at le ⊢; omega⟩

end FastLDMI.Blocking.Forest
