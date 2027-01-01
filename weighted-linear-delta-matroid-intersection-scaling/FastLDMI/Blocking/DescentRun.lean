import FastLDMI.Blocking.DescentCode

/-! Iterate the low scan and materialize the active rows. -/

namespace FastLDMI.Blocking.Layers
open Sparse Forest MM
open Sparse.Step (fee)

variable (K : Type) [Field K] [DecidableEq K] {n : ℕ}

def walk (m : Fin n → Fin n) (g : Fin n → ℤ) (e : Fin n → Bool)
    (T : Cols n) (o : Fin n) (p : ℤ) : ℕ → Result (Steps (Fin n))
  | 0 =>
    let z := edit (fun _ => none) o (some [])
    ⟨z.value,2+1+2+1+2+z.cost⟩
  | k+1 =>
    let z := walk m g e T o p k
    let r := descentRun (K := K) m g e T z.value (p+k+1)
    ⟨r.value,2+2+1+z.cost+4+2+r.cost⟩

def flagsCode : Step K n (((Fin n → Fin n) × Steps (Fin n)) × Fin n) Bool :=
  open Sparse.Step in
  (fst.right.get (fst.left.get snd)).present

theorem flagsValue (m : Fin n → Fin n) (P : Steps (Fin n)) (i : Fin n) :
    (flagsCode K).val ((m,P),i) = active m P i := by
  simp only [flagsCode,Step.present_val]
  rfl

theorem flagsSize : (flagsCode K (n := n)).size ≤ 32 := by
  simp only [flagsCode,Step.present,Step.opt,Step.get,Step.bit,Step.left,Step.right,Step.size,
    Step.pair,Step.via,Step.fst,Step.snd,Step.atom,Core.size]
  decide

def forward (m : Fin n → Fin n) (g : Fin n → ℤ) (e : Fin n → Bool)
    (T : Cols n) (o : Fin n) (p : ℤ) (k : ℕ) :=
  let r := walk K m g e T o p k
  let v := tabulate (flagsCode K) (m,r.value) false
  (⟨(r.value,v.value),1+r.cost+2+1+2+v.cost+3⟩ : Result (Steps (Fin n) × (Fin n → Bool)))

variable {K} {R : Records (Fin n) K} {T : Cols n} {o : Fin n} {h : ℕ}

theorem walk_spec (a : Plane R o h) (u : Listed R.A T) (k : ℕ) (le : R.g o + (k:ℤ) ≤ h) :
    let r := walk K R.m R.g (mask R) T o (R.g o) k
    Seen R o r.value (R.g o+k) ∧
    r.cost ≤ 258*((k+1)*(1+n)+window (T ∘ R.m) R.g (R.g o) k)*fee n := by
  have f := fee_ge n
  induction k with
  | zero =>
    have c : (edit (fun _ => none) o (some ([] : List (Fin n)))).cost ≤ fee n :=
      (edit_le ..).trans (Nat.le_add_right ..)
    simp only [walk,Nat.cast_zero,add_zero,window_zero,zero_add,one_mul]
    exact ⟨a.seed_valid,by simp only [mul_add,add_mul,mul_assoc,mul_one]; omega⟩
  | succ k ih =>
    obtain ⟨p,b⟩ := ih (by omega)
    have := a.even
    obtain ⟨q,c⟩ := descent_spec p (by omega) (by omega) u
    simp only [walk,Nat.cast_succ,← add_assoc (R.g o),window_succ]
    refine ⟨q,?_⟩
    simp only [add_mul,mul_add,mul_assoc,mul_one,one_mul] at b c ⊢
    omega

theorem forward_spec (a : Plane R o h) (u : Listed R.A T) {k : ℕ} (e : R.g o + (k:ℤ) = h) :
    let r := forward K R.m R.g (mask R) T o (R.g o) k
    Seen R o r.value.1 h ∧ r.value.2 = active R.m r.value.1 ∧
    r.cost ≤ 400*((k+1)*(1+n)+mass T)*fee n := by
  obtain ⟨p,b⟩ := walk_spec a u k e.le
  rw [e] at p
  let w := walk K R.m R.g (mask R) T o (R.g o) k
  obtain ⟨v,c⟩ := tabulate_spec (flagsCode K) (R.m,w.value) false
  simp only [flagsValue] at v
  refine ⟨p,v,?_⟩
  have l : window (T ∘ R.m) R.g (R.g o) k ≤ mass T :=
    (window_le ..).trans (mass_permute a T).le
  replace b := b.trans (show _ ≤ 258*((k+1)*(1+n)+mass T)*fee n from by gcongr)
  replace c := c.trans (show _ ≤ (3+(32+33)*n)*fee n from by gcongr; exact flagsSize _)
  have := fee_ge n
  simp only [forward,w,add_mul,mul_add,mul_assoc,mul_one,one_mul] at b c ⊢
  omega

end FastLDMI.Blocking.Layers
