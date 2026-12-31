import Rank2.Local.Directions
import Rank2.Internal.Price

/-! A dictionary of pairs of identifiers, reused without clearing it. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

theorem store {A B : Wire} [DecidableEq I] {p : Code A (Table I B)} {q : Code A (Addr I)}
    {t : Code A B} {x : A K} {a : I → B K} {j : I} {y : B K}
    (hp : Cost g p x a w h) (hq : Cost g q x j u h) (ht : Cost g t x y v h) :
    Cost g (p.write q t) x (Function.update a j y) (w+(u+(v+1))) h := by
  refine ⟨?_,?_⟩
  · simp only [Meets,Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,
      hp.run.1,hq.run.1,ht.run.1,Nat.max_zero,true_and]
    exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add hq.run.2.1 (Nat.add_le_add_right ht.run.2.1 _)),
      max_le hp.run.2.2 (max_le hq.run.2.2 ht.run.2.2)⟩
  · intro i
    change Low g h B (Function.update a j y i)
    by_cases he : i = j
    · rw [he,Function.update_self]; exact ht.low
    · rw [Function.update_of_ne he]; exact hp.low i

abbrev Ids (n : ℕ) := Table (Fin n) (Addr (Fin n))
abbrev Dict (n : ℕ) := Table (Fin n) (Ids n)
abbrev Pairs (n : ℕ) := Both (Both (Ids n) (Ids n)) (Dict n)

def blank (n : ℕ) {A : Wire} : Code A (Dict n) :=
  .tab fun i => .tab fun _ => .addr i

theorem blank_ok {A : Wire} (g : Gauge K) (x : A K) (n : ℕ) :
    Cost g (blank n) x (fun i _ => i) (n*(n*3+2)) 0 := by
  simpa only [Fintype.card_fin] using!
    Cost.table (fun i : Fin n => Cost.table (fun _ : Fin n => Cost.addr g x i))

def fill (i : Fin n) : Code (Pairs n) (Pairs n) :=
  let a := atIdx (.seq .fst .fst) i
  let b := atIdx (.seq .fst .snd) i
  .pair .fst (.write .snd a (.write (.read .snd a) b (.addr i)))

variable {f t : Fin n → Fin n} {L : Fin n → Fin n → Fin n}

def set (L : Fin n → Fin n → Fin n) (a b i : Fin n) :=
  Function.update L a (Function.update (L a) b i)

theorem fill_ok (g : Gauge K) (f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) (i : Fin n) :
    Cost g (fill i) ((f,t),L) ((f,t),set L (f i) (t i) i) 10 0 := by
  let X : Pairs n K := ((f,t),L)
  have hX : Low g 0 (Pairs n) X := ⟨⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => trivial⟩
  have ho := Cost.fst (B:=Both (Ids n) (Ids n)) (D:=Dict n) (h:=0) (g:=g) (y:=(f,t)) hX.1 L
  have hl := Cost.snd (A:=Both (Ids n) (Ids n)) (B:=Dict n) (h:=0) (g:=g) (y:=L) (f,t) hX.2
  have ha := ho.left.get i
  have hb := ho.right.get i
  have ht := (hl.read ha).weaken le_rfl (le_refl 0)
  have hm := ho.pair (store hl ha (store ht hb (Cost.addr g X i)))
  exact hm

def Has (f t : Fin n → Fin n) (L : Fin n → Fin n → Fin n) (i : Fin n) :=
  f (L (f i) (t i)) = f i ∧ t (L (f i) (t i)) = t i

theorem set_same (i : Fin n) : Has f t (set L (f i) (t i) i) i := by
  simp [Has,set]

theorem set_old {j : Fin n} (h : Has f t L j) (i : Fin n) :
    Has f t (set L (f i) (t i) i) j := by
  by_cases ha : f j = f i
  · by_cases hb : t j = t i
    · simp [Has,set,ha,hb]
    · unfold Has set
      rw [ha,Function.update_self,Function.update_of_ne hb]
      simpa [Has,ha] using h
  · unfold Has set; rw [Function.update_of_ne ha]; exact h

end Rank2.Keys
