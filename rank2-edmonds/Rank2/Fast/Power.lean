import Rank2.Fast.Rebuild

/-! Convolution circuits on powers of a fixed radix. The key contains
the nodes and the inverse of their Vandermonde matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def Valid (p : MulProc k n) (w u : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (z : Fin (2*k) → K) (W : GridMat k K) (a b : Fin n → K),
    2 ≤ h → Stage.Bounded g h z → Small g h W → W * Matrix.vandermonde z = 1 →
      Stage.Bounded g h a → Stage.Bounded g h b →
      Meets (p.run (height g) ((z,fun i j => W i j),a,b)) (conv a b) w (u*h) ∧
      Stage.Bounded g (u*h) (conv a b)

def leaf (k : ℕ) : MulProc k 1 :=
  .tab fun j => if j.val = 0 then
    .mul (atIdx (.seq .snd .fst) 0) (atIdx (.seq .snd .snd) 0) else .lit false

theorem leaf_valid (k : ℕ) : Valid (leaf k) 14 4 := by
  intro K _ _ g h z W a b hh _ _ _ ha hb
  let x : Inp k 1 K := ((z,fun i j => W i j),a,b)
  have h₁ : Cell g (atIdx (.seq .snd .fst) 0) x (a 0) 2 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha _⟩
  have h₂ : Cell g (atIdx (.seq .snd .snd) 0) x (b 0) 2 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb _⟩
  have hf (j : Fin (2*1)) : Cell g (if j.val = 0 then
      .mul (atIdx (.seq .snd .fst) 0) (atIdx (.seq .snd .snd) 0) else .lit false)
      x (conv a b j) 5 (4*h) := by
    simp only [conv,vec,poly,Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one,← map_mul,coeff_C]
    split
    · exact (h₁.mul h₂).relax le_rfl (by omega)
    · exact (Cell.zero _ _).relax (by decide) (by omega)
  exact Cell.vector hf

def layer (p : MulProc k n) : MulProc k (k*n) :=
  (Code.tab fun l => (branch l).seq p).keep (rebuild k n)

theorem stageC_pos (k : ℕ) : 1 ≤ stageC k := by
  unfold stageC
  exact one_le_pow₀ (by omega)

theorem layer_valid {p : MulProc k n} (hu : 1 ≤ u) (hp : Valid p w u) :
    Valid (layer p) (2*k*(branchW k*n+w+2)+rebuildW k*n) (stageC k*(u*stageC k)) := by
  intro K _ _ g h z W a b hh hz hw he ha hb
  let x : Inp k (k*n) K := ((z,fun i j => W i j),a,b)
  let y : Mixed k n K := fun l => conv (blend a (z l)) (blend b (z l))
  have h₁ : h ≤ stageC k*h := Nat.le_mul_of_pos_left _ (stageC_pos k)
  have h₂ : stageC k*h ≤ u*(stageC k*h) := Nat.le_mul_of_pos_left _ hu
  have h₃ : u*(stageC k*h) ≤ stageC k*(u*(stageC k*h)) :=
    Nat.le_mul_of_pos_left _ (stageC_pos k)
  have child (l : Fin (2*k)) : Meets (((branch l).seq p).run (height g) x) (y l)
      (branchW k*n+w) (u*(stageC k*h)) ∧ Stage.Bounded g (u*(stageC k*h)) (y l) := by
    obtain ⟨hc,ha',hb'⟩ := branch_ok hh hz ha hb W l
    obtain ⟨hc',hch⟩ := hp K g _ z W _ _ (hh.trans h₁) (hz.mono h₁) (hw.mono h₁) he ha' hb'
    exact ⟨(seq_meets hc hc').weaken le_rfl (max_le h₂ le_rfl),hch⟩
  have ht := Code.tab_meets fun l => (child l).1
  rw [Fintype.card_fin] at ht
  obtain ⟨hf,hg⟩ := rebuild_ok (x := (x,y)) (hh.trans (h₁.trans h₂))
    (hw.mono (h₁.trans h₂)) he a b rfl (fun _ => rfl) (fun i => (child i).2)
  rw [mul_assoc (stageC k),mul_assoc u]
  exact ⟨(keep_meets ht hf).weaken le_rfl (max_le h₃ le_rfl),hg⟩

def costC (k : ℕ) := 14 + 2*k*(branchW k+2)+rebuildW k

theorem power (k t : ℕ) (hk : 2 ≤ k) :
    ∃ p : MulProc k (k^t), Valid p (costC k*(t+1)*(2*k)^t) (4*(stageC k^2)^t) := by
  induction t with
  | zero =>
    use leaf k
    simp only [pow_zero,zero_add,mul_one]
    intro K _ _ g h z W a b hh hz hw he ha hb
    obtain ⟨hw',hb'⟩ := leaf_valid k K g h z W a b hh hz hw he ha hb
    exact ⟨hw'.weaken (by unfold costC; omega) le_rfl,hb'⟩
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih
    rw [pow_succ' k]
    have hu : 1 ≤ 4*(stageC k^2)^t := by
      have := stageC_pos k
      exact Nat.le_mul_of_pos_left _ (by decide) |>.trans' (one_le_pow₀ (one_le_pow₀ this))
    refine ⟨layer p,?_⟩
    intro K _ _ g h z W a b hh hz hw he ha hb
    obtain ⟨hw',hb'⟩ := layer_valid hu hp K g h z W a b hh hz hw he ha hb
    have ht : stageC k*(4*(stageC k^2)^t*stageC k) = 4*(stageC k^2)^(t+1) := by
      rw [pow_succ]; ring
    rw [ht] at hw' hb'
    refine ⟨hw'.weaken ?_ le_rfl,hb'⟩
    have h₁ : 1 ≤ (2*k)^t := one_le_pow₀ (by omega)
    have h₂ : k^t ≤ (2*k)^t := Nat.pow_le_pow_left (by omega) t
    calc
      _ ≤ 2*k*(branchW k*(2*k)^t+costC k*(t+1)*(2*k)^t+2*(2*k)^t)+rebuildW k*(2*k)^t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _) (Nat.le_mul_of_pos_right _ h₁)))
          (Nat.mul_le_mul_left _ h₂)
      _ = costC k*(t+1)*(2*k)^(t+1) + (2*k*(branchW k+2)+rebuildW k)*(2*k)^t := by
        rw [pow_succ]; ring
      _ ≤ costC k*(t+1)*(2*k)^(t+1) + costC k*(2*k)^(t+1) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul (by unfold costC; omega)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))) _
      _ = _ := by ring

end Rank2.Fast

