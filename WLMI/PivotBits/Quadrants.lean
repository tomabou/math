import WLMI.PivotBits.Elementary
import WLMI.Algebra.Sweep

/-!
# Resolving the quadrant routine into scalar residual sweeps

A partial generalized inverse is characterized by the action of its
Schur update inside every larger table. Each nested input is a restriction
of the current global residual, avoiding fresh height losses per depth.
-/
noncomputable section
namespace WLMI.PivotBits
open Matrix Gauss Finset

variable {I J K : Type} [Field K] {m : ℕ} {A B E : Sq K m}

def act (X : Matrix I J K) (r : Fin m → I) (c : Fin m → J) (B : Sq K m) :=
  X - X.submatrix id c * B * X.submatrix r id

def Sequential (A B : Sq K m) : Prop :=
  ∀ {I J : Type} [DecidableEq I] {X Y : Matrix I J K}, Trace X Y →
    ∀ (r : Fin m → I) (c : Fin m → J), Y.submatrix r c = A → Trace X (act Y r c B)

theorem act_restrict (Y : Matrix I J K) (r : Fin m → I) (c : Fin m → J) (B : Sq K m) :
    (act Y r c B).submatrix r c = res (Y.submatrix r c) B := by
  rw [res, ← Matrix.mul_assoc]
  ext u v
  simp [act,Matrix.mul_apply]

theorem act_fuse (Y : Matrix I J K) (r : Fin m → I) (c : Fin m → J) (B E : Sq K m) :
    act (act Y r c B) r c E = act Y r c (Gauss.append (Y.submatrix r c) B E) := by
  have h₁ : (act Y r c B).submatrix id c =
      Y.submatrix id c * (1 - B * Y.submatrix r c) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]
    ext u v
    simp [act,Matrix.mul_apply]
  have h₂ : (act Y r c B).submatrix r id =
      (1 - Y.submatrix r c * B) * Y.submatrix r id := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    ext u v
    simp [act,Matrix.mul_apply]
  rw [act,h₁,h₂,act,act,Gauss.append,Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.mul_assoc, sub_add_eq_sub_sub]

theorem Sequential.join (hb : Sequential A B) (he : Sequential (res A B) E) :
    Sequential A (Gauss.append A B E) := by
  intro I J _ X Y h r c ha
  subst A
  rw [← act_fuse]
  exact he (hb h r c rfl) r c (act_restrict Y r c B)

theorem Sequential.zero (A : Sq K m) : Sequential A 0 := by
  intro I J _ X Y h r c ha
  simpa [act] using h

theorem Sequential.one (A : Sq K 1) : Sequential A (Gauss.scalar A) := by
  intro I J _ X Y h r c ha
  subst A
  have hs : act Y r c (Gauss.scalar (Y.submatrix r c)) = wipe Y (r 0) (c 0) := by
    ext u v
    simp [act,Gauss.scalar,wipe,Matrix.mul_apply,div_eq_mul_inv]
    ring
  rw [hs]
  exact h.residual _ _

theorem act_place (Y : Matrix I J K) (r : Fin (m+m) → I) (c : Fin (m+m) → J)
    (s t : Bool) (B : Sq K m) :
    act Y r c (place t s B) = act Y (r ∘ atSide s) (c ∘ atSide t) B := by
  ext u v
  simp only [act,Matrix.sub_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Function.comp_apply]
  congr 1
  rw [sum_side s _ (by intro i; simp [place_other])]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_side t (fun k => Y u (c k) * place t s B k (atSide s j))
    (by intro i; rw [place_zero _ _ _ _ _,mul_zero])]
  simp only [place_known]

theorem Sequential.quad {A : Sq K (m+m)} {s t : Bool}
    (hb : Sequential (part s t A) B) : Sequential A (place t s B) := by
  intro I J _ X Y h r c ha
  subst A
  rw [act_place]
  exact hb h _ _ rfl

theorem Sequential.next {A B : Sq K (m+m)} (hb : Sequential A B)
    {f : Sq K m → Sq K m} (hf : ∀ C, Sequential C (f C)) (s t : Bool) :
    Sequential A (Gauss.update f s t A B) :=
  hb.join (Sequential.quad (hf _))

theorem Sequential.four {f : Sq K m → Sq K m} (hf : ∀ C, Sequential C (f C))
    (A : Sq K (m+m)) : Sequential A (Gauss.sweep f A) :=
  Sequential.next (Sequential.next (Sequential.next (Sequential.next (Sequential.zero A) hf false false) hf true false) hf false true) hf true true

/-- All nested quadrant calls are restrictions of a single sweep history. -/
def Local {I J : Type} [DecidableEq I] (X : Matrix I J K) (A : Sq K m) : Prop :=
  ∃ (Y : Matrix I J K) (r : Fin m → I) (c : Fin m → J), Trace X Y ∧ Y.submatrix r c = A

variable [DecidableEq I] {X : Matrix I J K}

theorem Local.update (loc : Local X A) (hs : Sequential A B) : Local X (res A B) := by
  obtain ⟨Y,r,c,h,ha⟩ := loc
  subst A
  exact ⟨_, r, c, hs h r c rfl, act_restrict _ _ _ _⟩

theorem Local.part {A : Sq K (m+m)} (loc : Local X A) (s t : Bool) :
    Local X (Gauss.part s t A) := by
  obtain ⟨Y,r,c,h,ha⟩ := loc
  subst A
  exact ⟨Y,r ∘ atSide s,c ∘ atSide t,h,rfl⟩

/-- The lower right block of this particular global sweep is the local inverse. -/
def aug (A : Sq K m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  .of fun i j => Sum.elim (fun u => Sum.elim (A u) ((1 : Sq K m) u) j)
    (fun u => Sum.elim ((1 : Sq K m) u) (fun _ => 0) j) i

theorem Sequential.inverse (hs : Sequential A B) : Local (aug A) (-B) := by
  refine ⟨_,Sum.inr,Sum.inr,hs (.start (A := aug A)) Sum.inl Sum.inl rfl,?_⟩
  ext u v
  simp [act,aug,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

end WLMI.PivotBits
