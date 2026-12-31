import Rank2.Internal.ValueLabels

/-! The same Schur-complement execution as for rank, with a single scalar
product and two label tables added at each internal node. The determinant of
a genuine submatrix bounds that product's height, independently of depth. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim Run Code

variable {I J : Type} [Fintype I] [Fintype J] {K : Type} [Field K] [DecidableEq K]
  {N n b H w t : ℕ} {k : Kit I J}

def Good (q : Collect I J) (w N b H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (h : Gauge K) (A : Matrix I J K),
    Origin h N b A →
    ∃ (r : ℕ) (P : Matrix J I K) (f : Fin r ↪ I) (g : Fin r ↪ J) (p : I → ℕ) (q' : J → ℕ),
      Meets (q.run (height h) A) ((r,P),(p,q'),(A.submatrix f g).det) w (peakBound N b H) ∧
      Pinned A P f g ∧ Marks f p ∧ Marks g q'

theorem Good.weaken {q : Collect I J} (hq : Good q t N b H) (ht : t ≤ w) : Good q w N b H := by
  intro K _ _ h A ha
  obtain ⟨r,P,f,g,p,q',hr,hP⟩ := hq K h _ ha
  exact ⟨r,P,f,g,p,q',hr.weaken ht le_rfl,hP⟩

def front : Code (Halfway I J) (Half I J) := .pair .fst (.seq .snd .fst)
def combineInput : Code (Joined I J) (Two I J) := .pair (.seq .fst front) (.seq .snd .fst)
def product : Code (Joined I J) Scalar :=
  .mul (.seq .fst (.seq .snd (.seq .snd .snd))) (.seq .snd (.seq .snd .snd))

def splice (k : Kit I J) : Code (Joined I J) (Ticket (I ⊕ I) J) :=
  .pair (.seq combineInput (combine k)) (.pair forward product)

def expand (k : Kit I J) (q : Collect I J) : Collect (I ⊕ I) J :=
  (upper.seq q).keep (((front.seq (residualCode k)).seq q).keep (splice k))

omit [Fintype I] [Fintype J] in
theorem product_ok {h : K → ℕ} {B : ℕ} {x : Joined I J K} {y : K}
    (he : y = x.1.2.2.2 * x.2.2.2) (hh : h y ≤ B) :
    Meets (product.run h x) y 1 B := by
  subst y
  exact ⟨rfl,le_rfl,max_le (Nat.zero_le _) (max_le (Nat.zero_le _) hh)⟩

variable {h : Gauge K} {M : Matrix (I ⊕ I) J K} {P Q : Matrix J I K} {r s : ℕ}
  {f : Fin r ↪ I} {g : Fin r ↪ J} {u : Fin s ↪ I} {v : Fin s ↪ J}

theorem splice_ok (hk : k.Valid w H) (hn : SizeOK I J n N)
    (hm : Origin h N b M) (hp : Pinned M.toRows₁ P f g)
    (hq : Pinned (residual M.toRows₁ P M.toRows₂) Q u v)
    (p : I → ℕ) (q : J → ℕ) (a : I → ℕ) (d : J → ℕ) :
    Meets ((splice k).run (height h)
      ((M,(r,P),(p,q),(M.toRows₁.submatrix f g).det),
        (s,Q),(a,d),((residual M.toRows₁ P M.toRows₂).submatrix u v).det))
      ((r+s,merge M.toRows₁ P M.toRows₂ Q),
        (along r p a, across r q d),(M.submatrix (rowMap f u) (colMap g v (separate hp hq))).det)
      (111*(n*n)+6*w+2) (peakBound N b H) := by
  let x : Joined I J K :=
    ((M,(r,P),(p,q),(M.toRows₁.submatrix f g).det),
        (s,Q),(a,d),((residual M.toRows₁ P M.toRows₂).submatrix u v).det)
  have hc : Meets (combineInput.run (height h) x) ((M,r,P),s,Q) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ho := seq_meets hc (combine_meets hk hn hm ⟨_,_,hp⟩ ⟨_,_,hq⟩)
  have hy := determinant_join hp hq
  rw [fromRows_toRows] at hy
  have hh := determinant_bound hm.small (hn.left.trans hn.total)
    (rowMap f u) (colMap g v (separate hp hq))
  have hg := pair_meets (forward_ok hn x) (product_ok (x := x) hy hh)
  exact (pair_meets ho hg).weaken (by omega) (by unfold peakBound mergeBound; omega)

omit [Field K] [DecidableEq K] in
theorem expand_good (hk : k.Valid w H) (hn : SizeOK I J n N)
    {q : Collect I J} (hq : Good q t N b H) :
    Good (expand k q) (2*t + 176*(n*n) + 8*w + 2) N b H := by
  intro K _ _ h M hm
  obtain ⟨r,P,f,g,p,q',hr,hp,hf,hg⟩ := hq K h M.toRows₁ hm.top
  have hp' : Pivot M.toRows₁ r P := ⟨f,g,hp⟩
  obtain ⟨s,Q,u,v,a,d,hs,hQ,hu,hv⟩ := hq K h _ (hm.next hp')
  have ho := hp.merge hQ
  rw [fromRows_toRows] at ho
  refine ⟨_,_,_,_,_,_,?_,ho,hf.along_map hu,hg.across_map hv _⟩
  have ha := getRows_meets h M Sum.inl id hn.pos hn.i hn.right
  have hb := residual_meets hk hn hm hp'
  have hc := splice_ok hk hn hm hp hQ p q' a d
  have h₀ : Meets (front.run (height h) (M,(r,P),(p,q'),(M.toRows₁.submatrix f g).det))
      (M,r,P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold Reads at ha hb
  exact (keep_meets (seq_meets ha hr)
    (keep_meets (seq_meets (seq_meets h₀ hb) hs) hc)).weaken
      (by omega) (by unfold peakBound; omega)

end Rank2.Value
