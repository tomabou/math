import FastLDMI.Blocking.HarvestCode

/-! The two menu subroutines and their complete cost bounds. -/

namespace FastLDMI.Blocking.Layers
open Sparse MM
open Sparse.Step (fee)

variable {K : Type} [Field K] [DecidableEq K] {n d : ℕ}
    {R : Records (Fin n) K} {P : Steps (Fin n)} {o : Fin n} {h : ℕ} {t : ℤ}
    {F : List (Arc (Fin n))} {N : List (Label (Fin n))}

def lowRun (g : Fin n → ℤ) (P : Steps (Fin n)) (rows : Fin n → Word.Short K d) (t : ℤ) :=
  let I := every n
  let s := screen lowCode (g,P,rows,t) I.value
  let z := Word.compress s.value
  (⟨z.value,1+I.cost+4+3+s.cost+2+z.cost+2⟩ : Result (List (Item K n d)))

theorem lowRun_spec (a : Plane R o h) (p : Seen R o P h) (mid : t ≤ (h:ℤ))
    (rows : Fin n → Word.Short K d) :
    let r := lowRun R.g P rows t
    Output R o rows t r.value ∧ r.cost ≤ 2000*(1+n)*(fee n+fee d) := by
  let Q : Args K n d := (R.g,P,rows,t)
  let I := (every n).value
  obtain ⟨v,b⟩ := screen_spec lowCode Q I
  obtain ⟨w,u⟩ := Word.compress_spec (screen lowCode Q I).value
  dsimp only [lowRun]
  have spans : Spans R o rows t (screen lowCode Q I).value := by
    rw [v]
    simp only [lowValue]
    exact low_spans a p mid (every_mem n)
  refine ⟨spans.menu w,?_⟩
  have c : (screen lowCode Q I).value.length ≤ n := by
    rw [v]
    apply Nat.le_trans _ (every_length n).le
    exact List.length_filterMap_le ..
  have i := every_bound n
  have paid := fee_ge n
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left u _) _)
  have l : (screen lowCode Q I).cost ≤ (1+(256+32)*n)*fee n := by
    rw [show I.length = n from every_length n] at b
    exact b.trans (by gcongr; exact lowSize)
  have j := Nat.mul_le_mul_right (fee d) c
  simp only [Q,I,mul_add,add_mul,mul_one,one_mul,mul_assoc] at i j l ⊢
  omega

def highRun (P : Steps (Fin n)) (m : Fin n → Fin n) (B : Forest.Mat K n)
    (rows : Fin n → Word.Short K d) (N : List (Label (Fin n))) :=
  let s := pairs batchCode (P,m,B,rows) N
  let z := Word.compress s.value
  (⟨z.value,4+3+s.cost+2+z.cost+2⟩ : Result (List (Item K n d)))

theorem highRun_spec (w : Shell R o P h t F N) {rows : Fin n → Word.Short K d}
    (a : FitPair R o rows) :
    let r := highRun P R.m (field R t) rows N
    Output R o rows t r.value ∧ r.cost ≤ 5000*(1+n)*(fee n+fee d) := by
  let Q : Pay K n d := (P,R.m,field R t,rows)
  obtain ⟨v,b,c⟩ := pairs_spec batchCode Q N (by
    intro x; rw [batchValue]; exact batch_length ..)
  obtain ⟨z,u⟩ := Word.compress_spec (pairs batchCode Q N).value
  have spans : Spans R o rows t (pairs batchCode Q N).value := by
    rw [v]
    simp only [batchValue]
    exact w.spans a
  refine ⟨spans.menu z,?_⟩
  have l : N.length ≤ n := by
    rw [w.labels.length]
    simpa using w.net.sparse.length
  have s : (pairs batchCode Q N).cost ≤ (1+(2048+64)*n)*fee n :=
    c.trans (by gcongr; exact batchSize)
  have f := fee_ge n
  replace u := u.trans (show _ ≤ 1110*(1+2*n)*fee d from by gcongr; exact b.trans (by gcongr))
  dsimp only [highRun]
  simp only [Q,mul_add,add_mul,mul_one,one_mul,mul_assoc] at s u ⊢
  omega

end FastLDMI.Blocking.Layers
