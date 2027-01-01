import FastLDMI.Blocking.Genesis

/-! One complete high layer, including output selection and saved paths. -/

namespace FastLDMI.Blocking.Layers
open Sparse Forest MM
open Sparse.Step (fee)

variable (K : Type) [Field K] [DecidableEq K] {n d : ℕ}

def tieCode : Step K n (Unit × Cable (Fin n)) (Arc (Fin n)) :=
  open Sparse.Step in
  let q := snd.right
  snd.left.pair (q.left.left.push (q.left.right.push q.right))

theorem tie_value (e : Cable (Fin n)) : (tieCode K).val ((),e) = tie e := rfl

theorem tie_size : (tieCode K (n := n)).size ≤ 64 := by
  simp only [tieCode,Step.size,Step.push,Step.left,Step.right,Step.via,Step.pair,
    Step.fst,Step.snd,Step.atom,Core.size]
  decide

variable {K} {R : Records (Fin n) K} {T : Cols n} {P : Steps (Fin n)}
    {o : Fin n} {h : ℕ} {t : ℤ} {F : List (Arc (Fin n))}
    {rows : Fin n → Word.Short K d}

abbrev Lift (K : Type) (n d : ℕ) := List (Item K n d) × List (Arc (Fin n))

def ridge (B : Mat K n) (s c : Cols n) (m : Fin n → Fin n) (P : Steps (Fin n))
    (a : Fin n → Bool) (rows : Fin n → Word.Short K d) (F : List (Arc (Fin n))) :=
  let r := advanceRun B c s a F
  let L := collect (tieCode K) () r.value.2
  let v := highRun P m B rows r.value.1
  (⟨(v.value,L.value),1+r.cost+1+2+L.cost+1+2+v.cost+3⟩ : Result (Lift K n d))

theorem ridge_spec (a : Plane R o h) (p : Seen R o P h) (v : Net R P t F)
    (u : Listed R.A T) (hi : (h:ℤ) < t) (ok : FitPair R o rows) :
    let s := sides T R.m R.g (R.D-t)
    let c := panel T R.m R.g (active R.m P) t
    let r := ridge (field R t) s c R.m P (active R.m P) rows F
    Output R o rows t r.value.1 ∧ (t < R.D-R.g o → Net R P (t+1) r.value.2) ∧
    r.cost ≤ 18000*(1+n+countAt T R.g t+countAt T (reflected R) t)*(fee n+fee d) := by
  let s := sides T R.m R.g (R.D-t)
  let c := panel T R.m R.g (active R.m P) t
  let y := advanceRun (field R t) c s (active R.m P) F
  obtain ⟨g,w,hd,k,b⟩ := advance_spec (panel_index a u (active R.m P) t) (side_support u t)
    v.sparse (v.live_cover a p hi) (fun _ _ e => e.reverse)
  have l : Shell R o P h t F y.value.1 := ⟨a,p,hi,v,g⟩
  obtain ⟨e,q⟩ := collect_spec (tieCode K) () y.value.2
  obtain ⟨r,hc⟩ := highRun_spec l ok
  simp only [tie_value] at e
  refine ⟨r,fun lo => ?_,?_⟩
  · change Net R P (t+1) (collect (tieCode K) () y.value.2).value
    rw [e]
    exact v.rise a hi lo w hd k
  have len : y.value.2.length ≤ n := hd.length.trans_eq (Fintype.card_fin _)
  have m : F.length ≤ n := v.sparse.length.trans_eq (Fintype.card_fin _)
  rw [side_mass a] at b
  replace b := b.trans
    (show _ ≤ 6000*(1+n+countAt T (reflected R) t+countAt T R.g t+n)*fee n
      from by gcongr; exact panel_mass u _ _)
  replace q := q.trans (show _ ≤ (1+(64+16)*n)*fee n from by gcongr; exact tie_size _)
  have := fee_ge n
  simp only [ridge,y,s,c,mul_add,add_mul,mul_one,one_mul,mul_assoc] at hc q b ⊢
  omega

def riseRun (A : Mat K n) (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ)
    (P : Steps (Fin n)) (a : Fin n → Bool) (rows : Fin n → Word.Short K d)
    (D t : ℤ) (F : List (Arc (Fin n))) :=
  let r := panelRun A T m g a D t
  let y := ridge r.value.1 r.value.2.1 r.value.2.2 m P a rows F
  (⟨y.value,1+r.cost+5+2+y.cost+1⟩ : Result (Lift K n d))

theorem riseRun_spec (a : Plane R o h) (p : Seen R o P h) (v : Net R P t F)
    (u : Listed R.A T) (hi : (h:ℤ) < t) (ok : FitPair R o rows) :
    let r := riseRun R.A T R.m R.g P (active R.m P) rows R.D t F
    Output R o rows t r.value.1 ∧ (t < R.D-R.g o → Net R P (t+1) r.value.2) ∧
    r.cost ≤ 19000*(1+n+countAt T R.g t+countAt T (reflected R) t)*(fee n+fee d) := by
  obtain ⟨e,c⟩ := panelRun_spec u (active R.m P) t
  obtain ⟨h,q,b⟩ := ridge_spec a p v u hi ok
  simp only [riseRun,e]
  refine ⟨h,q,?_⟩
  have := fee_ge n
  simp only [mul_add,add_mul,mul_one,mul_assoc] at c b ⊢
  omega

end FastLDMI.Blocking.Layers
