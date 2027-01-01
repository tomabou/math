import FastLDMI.Blocking.Panel

/-! Compiled transfer matrix and sparse row and column indices. -/

namespace FastLDMI.Blocking.Layers
open Forest Sparse Sparse.Step MM

abbrev PickRows (n : ℕ) (B : Type) :=
  (Fin n → B) × (Fin n → Fin n) × (Fin n → ℤ) × ℤ × B

abbrev PickCols (n : ℕ) :=
  Cols n × (Fin n → Fin n) × (Fin n → ℤ) × (Fin n → Bool) × ℤ

variable (K : Type) [Field K] [DecidableEq K] {n : ℕ} {B : Type}

def selectCode : Step K n (PickRows n B × Fin n) B :=
  let i := fst.right.left.get snd
  let g := fst.right.right.left
  let s := fst.right.right.right.left
  let z := fst.right.right.right.right
  ((g.get i).equals s).cases (fst.left.get i) z

theorem selectValue (A : Fin n → B) (m : Fin n → Fin n) (g : Fin n → ℤ) (t : ℤ)
    (z : B) (i : Fin n) :
    (selectCode K).val ((A,m,g,t,z),i) = if g (m i) = t then A (m i) else z := by
  simp only [selectCode,Step.cases,equals_val,Step.get,via_val,pair,left,right,
    fst,snd,atom,decide_eq_true_eq]

theorem selectSize : (selectCode K (n := n) (B := B)).size ≤ 256 := by
  simp only [selectCode,Step.cases,equals,Step.both,Step.before,Step.get,via,pair,left,right,
    fst,snd,atom,size,Core.size]
  decide

def heads : Start K n (PickCols n) (Fin n) (Bag (Fin n)) :=
  let g := fst.right.right.left
  let t := fst.right.right.right.right
  (init.pair nil).pair (((g.get snd).equals t).cases (fst.left.get snd).right nil)

def insertRow : Scan K n (PickCols n) (Fin n) (Bag (Fin n)) :=
  let m := fst.left.right.left
  let a := fst.left.right.right.right.left
  let j := m.get snd.left
  let L := snd.right
  (a.get j).cases (L.left.inc.pair (j.push L.right)) L

theorem headsValue (A : PickCols n) (i : Fin n) :
    (heads K).val (A,i) =
      (pack [],if A.2.2.1 i = A.2.2.2.2 then (A.1 i).2 else []) := by
  simp only [heads,Step.cases,equals_val,Step.get,via_val,pair,left,right,
    fst,snd,atom,decide_eq_true_eq]
  rfl

theorem insertValue (A : PickCols n) (i x : Fin n) (w : Bag (Fin n)) :
    (insertRow K).val ((A,i),x,w) =
      if A.2.2.2.1 (A.2.1 x) then (w.1+1,A.2.1 x :: w.2) else w := rfl

theorem headsSize : (heads K (n := n)).size+4 ≤ 256 := by
  simp only [heads,Step.cases,equals,Step.both,Step.before,Step.get,Step.init,Step.nil,
    via,pair,left,right,fst,snd,atom,size,Core.size]
  decide

theorem insertSize : (insertRow K (n := n)).size+1 ≤ 256 := by
  simp only [insertRow,Step.cases,Step.get,Step.push,Step.inc,
    via,pair,left,right,fst,snd,atom,size,Core.size]
  decide

theorem panelValue (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ)
    (a : Fin n → Bool) (t : ℤ) :
    inner (heads K) (insertRow K) (T,m,g,a,t) = panel T m g a t := by
  funext i
  simp only [inner,headsValue,panel]
  split
  · generalize (T i).2 = L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons,insertValue,ih,List.map_cons,List.filter_cons]
      dsimp only
      cases a (m x) <;> rfl
  rfl

variable {K} {R : Records (Fin n) K} {T : Cols n} {o : Fin n} {h : ℕ}

def panelRun (A : Mat K n) (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ)
    (a : Fin n → Bool) (D t : ℤ) :=
  let z := tabulate (selectCode K) (A,m,g,D-t,fun _ => 0) (fun _ => 0)
  let b := tabulate (selectCode K) (T,m,g,D-t,pack []) (pack [])
  let c := grid (heads K) (insertRow K) (T,m,g,a,t) (pack [])
  (⟨(z.value,b.value,c.value),2+3+5+2+z.cost+4+5+2+b.cost+5+4+2+c.cost+5⟩ :
    Result (Mat K n × Cols n × Cols n))

theorem panelRun_spec (u : Listed R.A T) (a : Fin n → Bool) (t : ℤ) :
    let v := panelRun R.A T R.m R.g a R.D t
    v.value = (field R t,sides T R.m R.g (R.D-t),panel T R.m R.g a t) ∧
    v.cost ≤ 900*(1+n+countAt T R.g t)*fee n := by
  obtain ⟨z,p⟩ := tabulate_spec (selectCode K) (R.A,R.m,R.g,R.D-t,fun _ => (0:K)) (fun _ => 0)
  obtain ⟨b,q⟩ := tabulate_spec (selectCode K) (T,R.m,R.g,R.D-t,pack []) (pack [])
  let Q : PickCols n := (T,R.m,R.g,a,t)
  have c := (grid_spec (heads K) (insertRow K) Q (pack [])).1.trans
    (panelValue K T R.m R.g a t)
  have d := grid_billed (heads K) (insertRow K) Q (pack []) (headsSize K) (insertSize K)
  have l : (∑ i, ((heads K).val (Q,i)).2.length) = countAt T R.g t := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [headsValue,Q,u.length]
    split <;> rfl
  rw [l] at d
  dsimp only [panelRun]
  constructor
  · refine Prod.ext (z.trans ?_) (Prod.ext (b.trans ?_) c)
    · funext i; change _ = field R t i; rw [selectValue,field_row]; rfl
    · funext i; rw [selectValue]; rfl
  replace p := p.trans (show _ ≤ (3+(256+33)*n)*fee n from by gcongr; exact selectSize K)
  replace q := q.trans (show _ ≤ (3+(256+33)*n)*fee n from by gcongr; exact selectSize K)
  have := fee_ge n
  simp only [Q,add_mul,mul_add,mul_assoc,mul_one] at d p q ⊢
  omega

end FastLDMI.Blocking.Layers
