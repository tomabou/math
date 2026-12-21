import WLMI.Distances.Refresh

/-! # Persistent point updates without charging a whole-array copy -/
noncomputable section
namespace WLMI.Buffer
open Model Model.Build Fast Reduce Function
variable {K X : Type} [Field K] [DecidableEq K] {m n t a b u : ℕ}

structure Store (K X : Type) [Field K] [DecidableEq K] (n t a : ℕ) where
  Data : Type
  load : (Fin n → X) → Data
  set : Data → Fin n → X → Data
  get : Data → Fin n → X
  write : ∀ v i z, set (load v) i z = load (update v i z)
  read : ∀ v i, get (load v) i = v i
  make : Build K load t
  change : Build K (fun x : Data × Fin n × X => set x.1 x.2.1 x.2.2) a
  peek : Build K (fun x : Data × Fin n => get x.1 x.2) a

def Store.limit (A : Store K X n t a) (ht : t ≤ u) (ha : a ≤ b) :
    Store K X n u b :=
  ⟨A.Data,A.load,A.set,A.get,A.write,A.read,A.make.limit ht,A.change.limit ha,A.peek.limit ha⟩

def Store.unload (A : Store K X n t a) : Build K A.get (1+n*(a+3)) :=
  table A.peek

theorem Store.read_all (A : Store K X n t a) (v : Fin n → X) : A.get (A.load v) = v :=
  funext (A.read v)

def leaf : Store K X 1 8 4 where
  Data := X
  load v := v 0
  set _ _ z := z
  get x _ := x
  write := by intro v i z; have he : i = 0 := Subsingleton.elim _ _; simp [he]
  read := by intro v i; rw [Subsingleton.elim i 0]
  make := (Build.read (atom .copy) (atom (.index 0))).limit (by decide)
  change := (atom .snd).proj₂
  peek := (atom .fst).limit (by decide)

section
variable (A : Store K X m t a) (B : Store K X n u b)

abbrev Node := A.Data × B.Data

def load (v : Fin (m+n) → X) : Node A B := (A.load (lo v),B.load (hi v))

def put (p : Node A B) (i : Fin (m+n)) (z : X) :=
  match (finSumFinEquiv (m := m) (n := n)).symm i with
  | .inl j => (A.set p.1 j z,p.2)
  | .inr j => (p.1,B.set p.2 j z)

def get (p : Node A B) (i : Fin (m+n)) :=
  match (finSumFinEquiv (m := m) (n := n)).symm i with
  | .inl j => A.get p.1 j
  | .inr j => B.get p.2 j

theorem put_ok (v : Fin (m+n) → X) (i : Fin (m+n)) (z : X) :
    put A B (load A B v) i z = load A B (update v i z) := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j <;> simp only [put,load,A.write,B.write,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,lo_set,hi_set,hi_lo,lo_hi,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]

theorem get_ok (v : Fin (m+n) → X) (i : Fin (m+n)) :
    get A B (load A B v) i = v i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j <;> simp only [get,load,A.read,B.read,lo,hi,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

def loadCode : Build K (load A B) (10+t+u+(m+n)*20) := by
  apply Build.limit
  · unfold load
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

abbrev Edit := Node A B × Fin (m+n) × X

def putCode : Build K (fun z : Edit A B => put A B z.1 z.2.1 z.2.2)
    (max a b + 80) := by
  apply Build.limit
  · refine' (casesS (K := K) (p := fun z : Edit A B =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2.1)
      (f := fun z i => (A.set z.1.1 i z.2.2,z.1.2))
      (g := fun z i => (z.1.1,B.set z.1.2 i z.2.2)) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · apply pair
      · apply Build.seq (q := A.change)
          (f := fun z : Edit A B × Fin m => (z.1.1.1,z.2,z.1.2.2)); scalar
      · scalar
    · apply pair
      · scalar
      · apply Build.seq (q := B.change)
          (f := fun z : Edit A B × Fin n => (z.1.1.2,z.2,z.1.2.2)); scalar
    · intro z; unfold put
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2.1 <;> rfl
  · omega

def getCode : Build K (fun z : Node A B × Fin (m+n) => get A B z.1 z.2)
    (max a b + 80) := by
  apply Build.limit
  · refine' (casesS (K := K) (p := fun z : Node A B × Fin (m+n) =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2)
      (f := fun z i => A.get z.1.1 i)
      (g := fun z i => B.get z.1.2 i) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · exact (pair (atom .fst).proj₁.proj₁ (atom .snd)).seq A.peek
    · exact (pair (atom .fst).proj₁.proj₂ (atom .snd)).seq B.peek
    · intro z; unfold get
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2 <;> rfl
  · omega

def combine : Store K X (m+n) (10+t+u+(m+n)*20) (max a b + 80) :=
  ⟨Node A B,load A B,put A B,get A B,put_ok A B,get_ok A B,
    loadCode A B,putCode A B,getCode A B⟩
end

def balanced {m : ℕ} (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Store K X m (100*(k+1)*m) (100*(k+1)) := by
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

end WLMI.Buffer
