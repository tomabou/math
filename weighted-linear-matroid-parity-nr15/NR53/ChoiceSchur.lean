import NR53.Dense
import NR53.Argmax

/-! P.6. A column has a disjoint list of candidate coordinates, one of
which can represent the empty contribution. The owner array permits an
arbitrary interleaving of the lists. Column combinations are accumulated by
scalar updates, without a dense candidate-by-variable product. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim
variable {F Y X : Type} [Field F] {I : Type*}
  {a b d m n t : ℕ} {o : Mem ℕ} {Z : Grid F}

section

abbrev Pick (F Y : Type) := Mem F × Y
abbrev Picks (F Y : Type) := Mem (Pick F Y)

def weights (t n b : ℕ) (o : Mem ℕ) (v : Picks F Y) : Matrix (Fin t) (Fin n) F :=
  Matrix.of fun i j => if o i.val = b+j.val then (v j.val).1 i.val else 0

def collect (b : ℕ) (o : Mem ℕ) (v : Picks F Y) (z : Mem F) (t : ℕ) : Mem F :=
  scan (fun _ => 0) (fun k w => store w (o k)
    (w (o k) + z k * (v (o k-b)).1 k)) t

def gather (n t b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) : Grid F :=
  tab (fun _ => 0) n (fun i => collect b o v (Z i) t)

def applyTo (n t b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) : Grid F :=
  rectangle n n (fun i j => gather n t b o Z v i (b+j))

theorem collect_eq (o : Mem ℕ) (v : Picks F Y) (z : Mem F) (t b j : ℕ) :
    collect b o v z t (b+j) = ∑ k ∈ range t, z k *
      (if o k = b+j then (v j).1 k else 0) := by
  induction t with
  | zero => simp [collect,scan]
  | succ t ih =>
    change store (collect b o v z t) (o t)
      (collect b o v z t (o t)+z t * (v (o t-b)).1 t) _ = _
    rw [sum_range_succ]
    by_cases h : o t = b+j
    · simp [h,ih]
    · simp [store_other _ _ (Ne.symm h),h,ih]

theorem applied (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) (n t b : ℕ) :
    block n n (applyTo n t b o Z v) = block n t Z * weights t n b o v := by
  unfold applyTo
  rw [block_rect]
  ext i j
  change gather n t b o Z v i.val (b+j.val) = _
  simp only [gather,tab,ite_true,i.isLt,collect_eq,Matrix.mul_apply,block,weights,of_apply]
  exact (Fin.sum_univ_eq_sum_range (fun k => Z i.val k *
    (if o k = b+j.val then (v j.val).1 k else 0)) t).symm

def join (w : Pick F Y) (n : ℕ) (u v : Picks F Y) : Picks F Y :=
  tab w (n+n) (fun i => if i < n then u i else v (i-n))

omit [Field F] in
@[simp] theorem join_first (w : Pick F Y) (u v : Picks F Y) (i : Fin n) :
    join w n u v (Fin.castAdd n i).val = u i.val := by
  simp [join,tab,i.isLt,show i.val < n+n by omega]

omit [Field F] in
@[simp] theorem join_last (w : Pick F Y) (u v : Picks F Y) (i : Fin n) :
    join w n u v (Fin.natAdd n i).val = v i.val := by
  simp [join,tab,i.isLt]

def value (t i : ℕ) (o : Mem ℕ) (z u : Mem F) : F :=
  ∑ k : Fin t, z k.val * if o k.val = i then u k.val else 0

theorem at_col (v : Picks F Y) (i j : Fin n) :
    (block n t Z * weights t n b o v) i j =
      value t (b+j.val) o (Z i.val) (v j.val).1 := rfl

end

/-! Replacing the first half preserves all tests on the other half
after taking the Schur complement. The two coefficient tables use the
same candidate IDs and disjoint ranges of owner IDs. -/
section

def before (t n b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) :=
  block n t Z * weights t n b o v

def after (t n b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) :=
  before t n b o (lower n t Z) v

theorem after_at (v : Picks F Y) (i j : Fin n) :
    after t n b o Z v i j = value t (b+j.val) o (Z (n+i.val)) (v j.val).1 := by
  unfold after before lower
  rw [block_rect]
  rfl

def Seed (t n b : ℕ) (o : Mem ℕ) (Z : Grid F) (w : Mem F) : Prop :=
  before t n b o Z (fun _ => (w,())) = 1

variable {w : Mem F}

theorem Seed.left (h : Seed t (n+n) b o Z w) : Seed t n b o Z w := by
  unfold Seed before at *
  ext i j
  have e := congrFun (congrArg (fun A => A (Fin.castAdd n i)) h) (Fin.castAdd n j)
  simpa only [at_col,one_apply,Fin.ext_iff,Fin.val_castAdd] using e

theorem Seed.upper (h : Seed t (n+n) b o Z w) :
    before t n (b+n) o Z (fun _ => (w,())) = 0 := by
  unfold Seed before at *
  ext i j
  have e := congrFun (congrArg (fun A => A (Fin.castAdd n i)) h) (Fin.natAdd n j)
  simpa only [at_col,one_apply,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd,← add_assoc,
    ite_eq_right (show i.val ≠ n+j.val by omega),Matrix.zero_apply] using e

theorem Seed.lower (h : Seed t (n+n) b o Z w) :
    after t n (b+n) o Z (fun _ => (w,())) = 1 := by
  unfold Seed before at h
  ext i j
  have e := congrFun (congrArg (fun A => A (Fin.natAdd n i)) h) (Fin.natAdd n j)
  simpa only [after_at,at_col,one_apply,Fin.ext_iff,Fin.val_natAdd,← add_assoc,
    Nat.add_right_inj] using e

theorem split (w : Pick F Y) (u v : Picks F Y) :
    (before t (n+n) b o Z (join w n u v)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (before t n b o Z u) (before t n (b+n) o Z v)
        (after t n b o Z u) (after t n (b+n) o Z v) := by
  ext i j
  cases i <;> cases j <;>
    simp only [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      after_at,before,at_col,join_first,join_last] <;>
    simp only [Fin.val_castAdd,Fin.val_natAdd,add_assoc]

variable [DecidableEq F]

def correction (n t b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) :=
  mm n (applyTo n t b o (lower n t Z) v) (invert n (applyTo n t b o Z v)).2

def update (n t b : ℕ) (o : Mem ℕ) (Z : Grid F) (v : Picks F Y) : Grid F :=
  let X := wide ((n,n),correction n t b o Z v,Z) t
  rectangle n t (fun i k => Z (n+i) k - X i k)

theorem reduced (u : Picks F Y) (v : Picks F X) :
    before t n (b+n) o (update n t b o Z u) v =
      after t n (b+n) o Z v - block n n (correction n t b o Z u) * before t n (b+n) o Z v := by
  have e : block n t (update n t b o Z u) = block n t (lower n t Z) -
      block n n (correction n t b o Z u) * block n t Z := by
    unfold update lower
    dsimp only
    rw [block_rect,block_rect,← block_wide]
    rfl
  unfold after before
  rw [e,Matrix.sub_mul,Matrix.mul_assoc]

theorem Seed.right (h : Seed t (n+n) b o Z w) (u : Picks F Y) :
    Seed t n (b+n) o (update n t b o Z u) w := by
  unfold Seed
  rw [reduced,h.lower,h.upper,Matrix.mul_zero,sub_zero]

theorem valid_join (w : Pick F Y) (u v : Picks F Y)
    (l : IsUnit (before t n b o Z u))
    (r : IsUnit (before t n (b+n) o (update n t b o Z u) v)) :
    IsUnit (before t (n+n) b o Z (join w n u v)) := by
  rw [← Matrix.isUnit_submatrix_equiv (finSumFinEquiv (m:=n) (n:=n)) finSumFinEquiv,
    split,Matrix.isUnit_iff_isUnit_det]
  have e := (Matrix.isUnit_iff_isUnit_det _).mp l
  let _ := Matrix.invertibleOfIsUnitDet _ e
  have h := invert_spec n (applyTo n t b o Z u)
  have q : IsUnit (block n n (applyTo n t b o Z u)) := by rw [applied];exact l
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  apply e.mul
  rw [reduced,correction,block_mm,h.2 (h.1.mpr q),applied,applied,
    Matrix.isUnit_iff_isUnit_det] at r
  exact r

end

/-! One call for each variable in index order. A local resolver receives
a linear test normalized on the current mixture. Its response may include
payload, for example the IDs of the real pairs selected below a branch. -/
section
variable [DecidableEq F]

abbrev Resolve (F Y : Type) := ℕ → Mem F → Pick F Y
def run (z : Pick F Y) (f : Resolve F Y) (o : Mem ℕ) (t : ℕ) :
    ℕ → ℕ → Grid F → Picks F Y
  | 0,b,Z => fun _ => f b (Z 0)
  | d+1,b,Z =>
    let n := 2^d
    let u := run z f o t d b Z
    join z n u (run z f o t d (b+n) (update n t b o Z u))

def Pass (t : ℕ) (o : Mem ℕ) (w : Mem F) (f : Resolve F Y) (R : ℕ → Pick F Y → Prop)
    (i : ℕ) : Prop :=
  ∀ z, value t i o z w = 1 → value t i o z (f i z).1 ≠ 0 ∧ R i (f i z)

theorem resolve (z : Pick F Y) (f : Resolve F Y) (w : Mem F) (R : ℕ → Pick F Y → Prop)
    (p : n = 2^d) (h : Seed t n b o Z w)
    (ok : ∀ j < n, Pass t o w f R (b+j)) :
    IsUnit (before t n b o Z (run z f o t d b Z)) ∧
      ∀ j < n, R (b+j) (run z f o t d b Z j) := by
  induction d generalizing n b Z with
  | zero =>
    simp at p
    subst n
    have e : value t (b+0) o (Z 0) w = 1 := by
      unfold Seed before at h
      simpa only [at_col,one_apply,ite_true,Fin.val_zero] using
        congrFun (congrArg (fun A => A 0) h) 0
    obtain ⟨v,r⟩ := ok 0 (by decide) (Z 0) e
    simp only [run,Matrix.isUnit_iff_isUnit_det,det_fin_one,isUnit_iff_ne_zero]
    refine ⟨v,fun j hj => ?_⟩
    rw [show j = 0 by omega]
    exact r
  | succ d ih =>
    rw [pow_succ,mul_two] at p
    subst n
    let m := 2^d
    let u := run z f o t d b Z
    obtain ⟨l,a⟩ := ih rfl h.left (fun j hj => ok j (by omega))
    obtain ⟨r,c⟩ := ih rfl (h.right u) (fun j hj => by rw [add_assoc];exact ok _ (by omega))
    rw [run]
    refine ⟨valid_join z _ _ l r,fun j hj => ?_⟩
    simp only [join,tab,ite_eq_left hj]
    split
    · exact a _ (by omega)
    · rw [show b+j = b+m+(j-m) by omega]
      exact c _ (by omega)

end

end NR53.Substitute
