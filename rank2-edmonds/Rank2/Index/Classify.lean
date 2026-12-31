import Rank2.Online.Address
import Rank2.Index.Column

/-! Projective classification of a dense table, with actual representatives
and charged pair dictionary initialization. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

variable [Fintype J] {D : Matrix (Fin n) J K} {p : Fin n → K}
    {f : Fin n → Fin n} {M : Fin n → Fin n → Fin n} {a : Fast.Labels d n}

theorem run_list (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hD : Low g h (Mat (Fin n) J) D) (hp : Stage.Bounded g h p)
    {l : List J} (hs : Shape (part D l) p f) (js : List J) :
    ∃ q k M', Cost g (loop (advance a) js) ((z,D),(p,f),M) ((z,D),(q,k),M')
      (js.length*(n*95+2*w)) (bump P n h)
      ∧ Shape (part D (js.reverse ++ l)) q k ∧ Stage.Bounded g h q := by
  induction js generalizing l p f M with
  | nil =>
    have hh : Low g h (Loop d n J) ((z,D),(p,f),M) :=
      ⟨⟨hz.2,hD⟩,⟨hp,fun _ => trivial⟩,fun _ _ => trivial⟩
    exact ⟨p,f,M,(Cost.arg hh).weaken (Nat.zero_le _) (by unfold bump; omega),hs,hp⟩
  | cons j js ih =>
    obtain ⟨q,k,Y,hk,he,hq⟩ := advance_ok (M:=M) ha hz hD hp j hs
    obtain ⟨q',k',Y',hk',he',hq'⟩ := ih (M:=Y) hq he
    exact ⟨_,_,_,(hk.seq hk').weaken (by rw [List.length_cons,Nat.add_mul,one_mul];omega)
      (max_le le_rfl le_rfl),by rw [List.reverse_cons,List.append_assoc]; exact he',hq'⟩

def start (d n : ℕ) (J : Type) : Code (Main d n J) (Loop d n J) :=
  .pair .arg (.pair (.pair (.tab fun _ => .lit false) (.tab fun i => .addr (base i))) (blank n))

omit [Fintype J] in
theorem start_ok (hz : Stage.Alphabet g h z) (hD : Low g h (Mat (Fin n) J) D) (hh : 2 ≤ h) :
    Cost g (start d n J) (z,D) ((z,D),((fun _ => 0),base),fun i _ => i) (n*(n*3+8)) h := by
  let X : Main d n J K := (z,D)
  have he := Cost.arg (show Low g h (Main d n J) X from ⟨hz.2,hD⟩)
  have ht := Cost.table (fun _ : Fin n => Cost.lit g X false)
  have hf := Cost.table (fun i : Fin n => Cost.addr g X (base i))
  rw [Fintype.card_fin] at ht hf
  exact (he.pair ((ht.pair hf).pair (blank_ok g X n))).weaken (by ring_nf; omega) (by omega)

def classify (a : Fast.Labels d n) (J : Type) [Fintype J] [Online.Address J] : Code (Main d n J) (Node n) :=
  .seq (start d n J) (.seq (loop (advance a) ((Online.ordered Finset.univ) : List J)) (.seq .snd .fst))

def classCost (n k w : ℕ) := n*(n*3+8)+k*(n*95+2*w)

theorem classify_ok [Online.Address J] (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hD : Low g h (Mat (Fin n) J) D) (hh : 2 ≤ h) :
    ∃ q k, Cost g (classify a J) (z,D) (q,k) (classCost n (Fintype.card J) w) (bump P n h)
      ∧ Shape D q k ∧ Stage.Bounded g h q := by
  have hp : Stage.Bounded g h (fun _ : Fin n => (0:K)) := fun _ => (height_zero _).trans hh
  obtain ⟨q,k,M,hk,he,hq⟩ := run_list (M:=fun i _ => i) ha hz hD hp (empty D) (Online.ordered Finset.univ)
  rw [Online.length_ordered,Finset.card_univ] at hk
  have hf : Cost g (.seq .snd .fst : Code (Loop d n J) (Node n)) ((z,D),(q,k),M) (q,k) 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hq,fun _ => trivial⟩
  refine ⟨q,k,((start_ok hz hD hh).seq (hk.seq hf)).weaken (by unfold classCost;omega)
    (by unfold bump; omega),change_cols he ?_,hq⟩
  intro i j c
  simp [part]

end Rank2.Keys
