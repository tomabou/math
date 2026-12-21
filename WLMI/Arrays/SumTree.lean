import WLMI.Arrays.Bisect

/-! # Scalar partial sums with logarithmic queries and changes -/
noncomputable section
namespace WLMI.SumTree
open Model Model.Build Fast Reduce Function
variable {K : Type} [Field K] [DecidableEq K] {m n t a b u : ℕ}

def partialSum (v : Fin m → K) (i : Fin m) := ∑ j, if j ≤ i then v j else 0

structure Store (K : Type) [Field K] [DecidableEq K] (n t a : ℕ) where
  Data : Type
  load : (Fin n → K) → Data
  set : Data → Fin n → K → Data
  get : Data → Fin n → K
  total : Data → K
  write : ∀ v i z, set (load v) i z = load (update v i z)
  read : ∀ v i, get (load v) i = partialSum v i
  all : ∀ v, total (load v) = ∑ i, v i
  make : Build K load t
  change : Build K (fun x : Data × Fin n × K => set x.1 x.2.1 x.2.2) a
  peek : Build K (fun x : Data × Fin n => get x.1 x.2) a
  tally : Build K total 2

def Store.limit (A : Store K n t a) (ht : t ≤ u) (ha : a ≤ b) :
    Store K n u b :=
  ⟨A.Data,A.load,A.set,A.get,A.total,A.write,A.read,A.all,A.make.limit ht,A.change.limit ha,
    A.peek.limit ha,A.tally⟩

def leaf : Store K 1 8 4 where
  Data := K
  load v := v 0
  set _ _ z := z
  get x _ := x
  total := id
  write := by intro v i z; have he : i = 0 := Subsingleton.elim _ _; simp [he]
  read := by intro v i; simp [partialSum]
  all := by intro v; simp
  make := (Build.read (atom .copy) (atom (.index 0))).limit (by decide)
  change := (atom .snd).proj₂
  peek := (atom .fst).limit (by decide)
  tally := atom .copy

section
variable (A : Store K m t a) (B : Store K n u b)

abbrev Node := K × A.Data × B.Data
def node (x : A.Data) (y : B.Data) : Node A B := (A.total x + B.total y,x,y)

def load (v : Fin (m+n) → K) : Node A B := node A B (A.load (lo v)) (B.load (hi v))

def put (p : Node A B) (i : Fin (m+n)) (z : K) :=
  match (finSumFinEquiv (m := m) (n := n)).symm i with
  | .inl j => node A B (A.set p.2.1 j z) p.2.2
  | .inr j => node A B p.2.1 (B.set p.2.2 j z)

def get (p : Node A B) (i : Fin (m+n)) :=
  match (finSumFinEquiv (m := m) (n := n)).symm i with
  | .inl j => A.get p.2.1 j
  | .inr j => A.total p.2.1 + B.get p.2.2 j

theorem put_ok (v : Fin (m+n) → K) (i : Fin (m+n)) (z : K) :
    put A B (load A B v) i z = load A B (update v i z) := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j <;> simp only [put,load,node,A.write,B.write,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,lo_set,hi_set,hi_lo,lo_hi,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]

theorem get_ok (v : Fin (m+n) → K) (i : Fin (m+n)) :
    get A B (load A B v) i = partialSum v i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  unfold partialSum
  rw [Fin.sum_univ_add]
  cases j with
  | inl j =>
    have h (k : Fin n) : ¬ Fin.natAdd m k ≤ Fin.castAdd n j := by
      simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd]; omega
    simp only [get,load,node,A.read,partialSum,lo,finSumFinEquiv_apply_left,
      finSumFinEquiv_symm_apply_castAdd,h,ite_false,Finset.sum_const_zero,add_zero]
    simp only [Fin.le_def,Fin.val_castAdd]
  | inr j =>
    have h (k : Fin m) : Fin.castAdd n k ≤ Fin.natAdd m j := by
      simp only [Fin.le_def,Fin.val_natAdd,Fin.val_castAdd]; omega
    simp only [get,load,node,A.all,B.read,partialSum,lo,hi,finSumFinEquiv_apply_right,
      finSumFinEquiv_symm_apply_natAdd,h,ite_true]
    simp only [Fin.le_def,Fin.val_natAdd,add_le_add_iff_left]

theorem total_ok (v : Fin (m+n) → K) :
    (load A B v).1 = ∑ i, v i := by
  rw [Fin.sum_univ_add]
  simp only [load,node,A.all,B.all,lo,hi]

def nodeCode : Build K (fun z : A.Data × B.Data => node A B z.1 z.2) 20 := by
  apply Build.limit
  · exact pair (kadd ((atom .fst).seq A.tally) ((atom .snd).seq B.tally)) (atom .copy)
  · decide

def loadCode : Build K (load A B) (50+t+u+(m+n)*20) := by
  apply Build.limit
  · apply Build.seq (q := nodeCode A B)
      (f := fun v => (A.load (lo v),B.load (hi v)))
    apply pair
    · apply Build.seq (q := A.make) (f := lo)
      apply table; unfold lo; apply Build.read
      · scalar
      · apply frontCode; scalar
    · apply Build.seq (q := B.make) (f := hi)
      apply table; unfold hi; apply Build.read
      · scalar
      · apply backCode; scalar
  · ring_nf; omega

abbrev Edit := Node A B × Fin (m+n) × K

def putCode : Build K (fun z : Edit A B => put A B z.1 z.2.1 z.2.2)
    (max a b + 130) := by
  apply Build.limit
  · refine' (casesS (K := K) (p := fun z : Edit A B =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2.1)
      (f := fun z i => node A B (A.set z.1.2.1 i z.2.2) z.1.2.2)
      (g := fun z i => node A B z.1.2.1 (B.set z.1.2.2 i z.2.2)) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · exact (pair ((pair (atom .fst).proj₁.proj₂.proj₁
        (pair (atom .snd) (atom .fst).proj₂.proj₂)).seq A.change)
        (atom .fst).proj₁.proj₂.proj₂).seq (nodeCode A B)
    · exact (pair (atom .fst).proj₁.proj₂.proj₁ ((pair (atom .fst).proj₁.proj₂.proj₂
        (pair (atom .snd) (atom .fst).proj₂.proj₂)).seq B.change)).seq (nodeCode A B)
    · intro z; unfold put
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2.1 <;> rfl
  · omega

def getCode : Build K (fun z : Node A B × Fin (m+n) => get A B z.1 z.2)
    (max a b + 130) := by
  apply Build.limit
  · refine' (casesS (K := K) (p := fun z : Node A B × Fin (m+n) =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2)
      (f := fun z i => A.get z.1.2.1 i)
      (g := fun z i => A.total z.1.2.1 + B.get z.1.2.2 i) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · exact (pair (atom .fst).proj₁.proj₂.proj₁ (atom .snd)).seq A.peek
    · exact kadd ((atom .fst).proj₁.proj₂.proj₁.seq A.tally)
        ((pair (atom .fst).proj₁.proj₂.proj₂ (atom .snd)).seq B.peek)
    · intro z; unfold get
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2 <;> rfl
  · omega

def combine : Store K (m+n) (50+t+u+(m+n)*20) (max a b + 130) :=
  ⟨Node A B,load A B,put A B,get A B,Prod.fst,put_ok A B,get_ok A B,total_ok A B,
    loadCode A B,putCode A B,getCode A B,atom .fst⟩
end

def balanced {m : ℕ} (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Store K m (200*(k+1)*m) (200*(k+1)) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h : m = 1 := by omega
    subst m
    exact leaf.limit (by decide) (by decide)
  | succ k ih =>
    by_cases h : m = 1
    · subst m
      exact leaf.limit (by simp; omega) (by omega)
    · rw [pow_succ] at hm
      let l := m/2
      let r := m-l
      have el : 0 < l := by unfold l; omega
      have er : 0 < r := by unfold r l; omega
      have hl : l ≤ 2^k := by unfold l; omega
      have hr : r ≤ 2^k := by unfold r l; omega
      have he : m = l+r := by unfold r l; omega
      let p := combine (ih el hl) (ih er hr)
      rw [he]
      apply p.limit
      · ring_nf; omega
      · omega

end WLMI.SumTree
