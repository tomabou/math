import FastLDMI.Blocking.Charges

/-! Compiled forward sweep. -/

namespace FastLDMI.Blocking.Layers
open Sparse Sparse.Step Forest MM

abbrev Down (n : ℕ) :=
  Steps (Fin n) × (Fin n → Bool) × (Fin n → ℤ) × (Fin n → Fin n) × Cols n × ℤ
abbrev Pre (n : ℕ) := Option (List (Fin n))

variable (K : Type) [Field K] [DecidableEq K] {n : ℕ}

def prep : Start K n (Down n) (Fin n) (Pre n) :=
  let a := fst.right
  let g := a.right.left
  let m := a.right.right.left
  let T := a.right.right.right.left
  let t := a.right.right.right.right
  let test := (a.left.get snd).both ((g.get snd).equals t)
  (fst.left.get snd).pair (test.cases (T.get (m.get snd)).right nil)

def down : Scan K n (Down n) (Fin n) (Pre n) :=
  let p := fst.left.left.get snd.left
  p.opt snd.right ((fst.left.right.push snd).some)

theorem prepSize : (prep K (n := n)).size+4 ≤ 256 := by
  simp only [prep,size,equals,both,before,Step.cases,Step.nil,Step.get,via,
    left,right,pair,fst,snd,atom,Core.size]
  decide

theorem downSize : (down K (n := n)).size+1 ≤ 256 := by
  simp only [down,size,Step.opt,Step.some,Step.push,Step.get,via,left,right,pair,fst,snd,
    atom,Core.size]
  decide

theorem downValue (q : Down n) (x i : Fin n) (s : Pre n) :
    (down K).val ((q,x),i,s) = extend q.1 x i s := by
  simp only [down,Step.opt,Step.get,left,right,via,pair,fst,snd,atom,extend]
  cases q.1 i <;> rfl

variable {K} {R : Records (Fin n) K} {T : Cols n} {P : Steps (Fin n)}
    {o : Fin n} {t : ℤ} {h : ℕ}

def mask (R : Records (Fin n) K) (i : Fin n) := decide (i ∈ R.E)

def downArgs (R : Records (Fin n) K) (T : Cols n) (P : Steps (Fin n)) (t : ℤ) : Down n :=
  (P,mask R,R.g,R.m,T,t)

theorem prepValue (i : Fin n) :
    (prep K).val (downArgs R T P t,i) = (P i,neighbours R T t i) := by
  simp only [prep,Step.cases,equals_val,both,Step.get,via_val,left,right,pair,fst,snd,atom,
    downArgs,mask,neighbours,Bool.and_eq_true,decide_eq_true_eq]
  rfl

def descentRun (m : Fin n → Fin n) (g : Fin n → ℤ) (e : Fin n → Bool)
    (T : Cols n) (P : Steps (Fin n)) (t : ℤ) :=
  let v := grid (prep K) (down K) (P,e,g,m,T,t) none
  (⟨v.value,6+1+2+v.cost⟩ : Result (Steps (Fin n)))

theorem descent_spec (s : Seen R o P t) (hi : 2*(t+1) ≤ R.D)
    (lo : R.g o ≤ t) (u : Listed R.A T) :
    let r := descentRun (K := K) R.m R.g (mask R) T P (t+1)
    Seen R o r.value (t+1) ∧
    r.cost ≤ 257*(1+n+countAt (T ∘ R.m) R.g (t+1))*fee n := by
  let Q := downArgs R T P (t+1)
  have e : inner (prep K) (down K) Q = descend R T P (t+1) := by
    funext i
    simp only [inner,Q,prepValue,downValue]
    rfl
  have v := (grid_spec (prep K) (down K) Q none).1.trans e
  have c := grid_billed (prep K) (down K) Q none (prepSize K) (downSize K)
  have l : (∑ i, ((prep K).val (Q,i)).2.length) ≤ countAt (T ∘ R.m) R.g (t+1) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [Q,prepValue,neighbours,Function.comp_apply,u.length]
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | grind
  refine ⟨?_,?_⟩
  · change Seen R o (grid (prep K) (down K) Q none).value _
    rw [v]
    exact s.next hi lo (incident u)
  replace c := c.trans (show _ ≤ 256*(1+n+countAt (T ∘ R.m) R.g (t+1))*fee n by gcongr)
  have := fee_ge n
  simp only [descentRun,Q,downArgs,mul_add,add_mul,mul_one,mul_assoc] at c ⊢
  omega

end FastLDMI.Blocking.Layers
