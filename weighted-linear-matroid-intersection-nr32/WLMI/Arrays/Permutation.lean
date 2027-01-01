import WLMI.Reduction.Sort

/-! # Mergesort for a supplied constant-cost total key -/
noncomputable section
namespace WLMI.Ordering
open Model Model.Build Reduce
open Reduce.Sort (Cursor fetch fetch_head fetchCode cmpIndex)
variable {K F B X : Type} [Field K] [DecidableEq K] [LinearOrder B]
  {k m n a b c t u h : ℕ}

structure Comparator (K F B : Type) [Field K] [DecidableEq K] [LinearOrder B] (n : ℕ) where
  value : F → Fin n → B
  code : Build K (fun z : F × Fin n × Fin n => decide (value z.1 z.2.1 ≤ value z.1 z.2.2)) 1000

variable (key : Comparator K F B n)
def before (w : F) (i j : Fin n) := decide (key.value w i ≤ key.value w j)

def choose (d : Fin n) (w : F) (x y : Option (Fin n)) (c : Cursor) : Fin n × Cursor :=
  if (if x = none then false else if y = none then true else before key w (x.getD d) (y.getD d))
  then (x.getD d,c.1+1,c.2) else (y.getD d,c.1,c.2+1)

def step (d : Fin n) (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n) (c : Cursor) :=
  choose key d w (fetch v c.1) (fetch u c.2) c

def rest (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n) (c : Cursor) :=
  ((List.ofFn v).drop c.1).merge ((List.ofFn u).drop c.2) (before key w)

theorem progress (d : Fin n) (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n)
    (c : Cursor) (h : rest key w v u c ≠ []) :
    rest key w v u c = (step key d w v u c).1 :: rest key w v u (step key d w v u c).2 := by
  dsimp only [step,rest] at h ⊢
  rw [fetch_head,fetch_head]
  cases hx : (List.ofFn v).drop c.1 with
  | nil =>
    cases hy : (List.ofFn u).drop c.2 with
    | nil => simp [hx,hy] at h
    | cons y ys =>
      simp [choose,← List.tail_drop,hx,hy]
  | cons x xs =>
    cases hy : (List.ofFn u).drop c.2 with
    | nil => simp [choose,← List.tail_drop,hx,hy]
    | cons y ys =>
      cases ht : before key w x y <;> simp [choose,ht,← List.tail_drop,hx,hy]

theorem produce_rest (d : Fin n) (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n)
    (a : ℕ) (c : Cursor) (h : (rest key w v u c).length = a) :
    List.ofFn (produce (step key d w v u) a c) = rest key w v u c := by
  induction a generalizing c with
  | zero => simp [List.length_eq_zero_iff.mp h]
  | succ a ih =>
    have he := progress key d w v u c (by intro he; simp [he] at h)
    rw [he,List.length_cons,Nat.succ.injEq] at h
    rw [produce,List.ofFn_cons,ih _ h,← he]

def merge (d : Fin n) (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n) :=
  produce (step key d w v u) (m+k) (0,0)

theorem merge_eq (d : Fin n) (w : F) (v : Fin m → Fin n) (u : Fin k → Fin n) :
    List.ofFn (merge key d w v u) = (List.ofFn v).merge (List.ofFn u) (before key w) := by
  unfold merge
  rw [produce_rest key _ _ _ _ _ _ (by simp [rest])]
  simp [rest]

def Sorted (w : F) (v : Fin m → Fin n) :=
  (List.ofFn v).Pairwise (fun i j => before key w i j = true)

theorem sorted_merge (d : Fin n) (w : F) {v : Fin m → Fin n} {u : Fin k → Fin n}
    (hv : Sorted key w v) (hu : Sorted key w u) : Sorted key w (merge key d w v u) := by
  rw [Sorted,merge_eq]
  apply List.pairwise_merge _ _ _ _ hv hu
  · intro x y z
    simp only [before,decide_eq_true_eq]
    exact le_trans
  · intro a b; simp [before,le_total]

theorem sorted_le {w : F} {v : Fin m → Fin n} (hv : Sorted key w v)
    {i j : Fin m} (h : i < j) : key.value w (v i) ≤ key.value w (v j) := by
  have := List.pairwise_iff_getElem.mp hv i j (by simp) (by simp) h
  simpa [before] using this

def compareAt {w : X → F} {i j : X → Fin n} (p : Build K w a)
    (q : Build K i b) (s : Build K j c) :
    Build K (fun x => before key (w x) (i x) (j x)) (a+(b+c+1)+1+1000) :=
  (p.pair (q.pair s)).seq key.code

abbrev Draw (F : Type) (n : ℕ) := F × Option (Fin n) × Option (Fin n) × Cursor
def chooseCode (d : Fin n) :
    Build K (fun z : Draw F n => choose key d z.1 z.2.1 z.2.2.1 z.2.2.2) 1180 := by
  apply limit
  · unfold choose
    apply branch
    · apply Build.cond
      · scalar
      · exact atom .no
      · apply Build.cond
        · scalar
        · exact atom .yes
        · apply compareAt key <;> scalar <;> exact atom (.index d)
    · scalar; exact atom (.index d)
    · scalar; exact atom (.index d)
  · decide

abbrev Two (F : Type) (n m k : ℕ) := F × (Fin m → Fin n) × (Fin k → Fin n)
def stepCode (d : Fin n) :
    Build K (fun z : Two F n m k × Cursor => step key d z.1.1 z.1.2.1 z.1.2.2 z.2) 1300 := by
  apply limit
  · unfold step
    apply Build.seq (q := chooseCode key d)
      (f := fun z : Two F n m k × Cursor =>
        (z.1.1,fetch z.1.2.1 z.2.1,fetch z.1.2.2 z.2.2,z.2))
    apply pair
    · scalar
    · apply pair
      · apply fetchCode <;> scalar
      · apply pair
        · apply fetchCode <;> scalar
        · scalar
  · decide

def mergeCode (d : Fin n) :
    Build K (fun z : Two F n m k => merge key d z.1 z.2.1 z.2.2) (7+(m+k)*1303) :=
  (emit (g := fun z : Two F n m k => step key d z.1 z.2.1 z.2.2) (f := fun _ => (0,0)) (m+k)
    (pair (atom .nzero) (atom .nzero)) (stepCode key d)).limit (by omega)

abbrev OrderIn (F : Type) (n m : ℕ) := F × (Fin m → Fin n)

structure Routine (m t : ℕ) where
  out : F → (Fin m → Fin n) → Fin m → Fin n
  code : Build K (fun z : OrderIn F n m => out z.1 z.2) t
  sorted : ∀ w v, Sorted key w (out w v)
  keeps : ∀ w v, (List.ofFn (out w v)).Perm (List.ofFn v)

def singleton : Routine key 1 2 where
  out _ v := v
  code := atom .snd
  sorted := by intro w v; simp [Sorted,List.ofFn_succ]
  keeps := by intro w v; exact List.Perm.refl _

def fstHalf (v : Fin (m+k) → Fin n) : Fin m → Fin n :=
  fun i => v (Fin.castAdd k i)

def sndHalf (v : Fin (m+k) → Fin n) : Fin k → Fin n :=
  fun i => v (Fin.natAdd m i)

def combine (d : Fin n) (A : Routine key m t) (B : Routine key k u) :
    Routine key (m+k) (40+t+u+(m+k)*1430) where
  out w v := merge key d w (A.out w (fstHalf v)) (B.out w (sndHalf v))
  sorted := fun w v => sorted_merge key _ _ (A.sorted _ _) (B.sorted _ _)
  keeps := by
    intro w v
    rw [merge_eq]
    refine List.merge_perm_append (before key w) |>.trans ?_
    rw [List.ofFn_add (f := v)]
    exact (A.keeps w (fstHalf v)).append (B.keeps w (sndHalf v))
  code := by
    apply limit
    · apply Build.seq (q := mergeCode key d) (f := fun z : OrderIn F n (m+k) =>
        (z.1,A.out z.1 (fstHalf z.2),B.out z.1 (sndHalf z.2)))
      apply pair
      · scalar
      · apply pair
        · apply Build.seq (q := A.code)
            (f := fun z : OrderIn F n (m+k) => (z.1,fstHalf z.2))
          apply pair
          · scalar
          · apply table; unfold fstHalf; apply Build.read
            · scalar
            · apply frontCode; scalar
        · apply Build.seq (q := B.code)
            (f := fun z : OrderIn F n (m+k) => (z.1,sndHalf z.2))
          apply pair
          · scalar
          · apply table; unfold sndHalf; apply Build.read
            · scalar
            · apply backCode; scalar
    · ring_nf; omega

variable {key}

def Routine.loosen (A : Routine key m t) (h : t ≤ u) : Routine key m u :=
  ⟨A.out,A.code.limit h,A.sorted,A.keeps⟩

variable (key)

def order (d : Fin n) (a : ℕ) (hp : 0 < m) (hm : m ≤ 2^a) :
    Routine key m (1500*(a+1)*m) := by
  induction a generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h : m = 1 := by omega
    subst m
    exact (singleton key).loosen (by decide)
  | succ a ih =>
    by_cases h : m = 1
    · subst m
      exact (singleton key).loosen (by simp; omega)
    · rw [pow_succ] at hm
      let u := m/2
      let v := m-u
      have eu : 0 < u := by unfold u; omega
      have ev : 0 < v := by unfold v u; omega
      have hu : u ≤ 2^a := by unfold u; omega
      have hv : v ≤ 2^a := by unfold v u; omega
      have he : m = u+v := by unfold v u; omega
      let p := combine key d (ih eu hu) (ih ev hv)
      rw [he]
      apply p.loosen
      ring_nf
      omega

variable {key}

theorem Routine.occurs (A : Routine key m t) (w : F) (v : Fin m → Fin n) (i : Fin m) :
    ∃ j, A.out w v j = v i :=
  List.mem_ofFn.mp ((A.keeps w v).mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))

end WLMI.Ordering
end

/-! # Sorting a permutation by its images gives the inverse map -/
noncomputable section
namespace WLMI.Ordering
open Model Model.Build Reduce
open Reduce.Sort (Cursor fetch fetch_head fetchCode cmpIndex)
variable {K F B X : Type} [Field K] [DecidableEq K] [LinearOrder B]
  {k m n a b c t u h : ℕ}
open Function

abbrev Perm (n : ℕ) := (Fin n → Fin n) × (Fin n → Fin n)

structure Correct (p : Perm n) : Prop where
  pos : ∀ i, p.2 (p.1 i) = i
  atIndex : ∀ j, p.1 (p.2 j) = j

theorem Correct.inj {p : Perm n} (hp : Correct p) : Injective p.1 :=
  LeftInverse.injective hp.pos

theorem Correct.onto {p : Perm n} (hp : Correct p) : Surjective p.1 :=
  fun i => ⟨_,hp.atIndex i⟩

def indices : Comparator K (Fin n → Fin n) (Fin n) n where
  value := fun v i => v i
  code := by
    apply Build.limit
    · apply cmpIndex <;> scalar
    · decide

def levels (n : ℕ) := Nat.clog 2 n

variable (key : Comparator K F B n) (hn : 0 < n)

def sort (w : F) := (order key ⟨0,hn⟩ (levels n) hn (Nat.le_pow_clog (by decide) n)).out w id

theorem bijective (w : F) : Bijective (sort key hn w) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun i => ?_,rfl⟩
  unfold sort
  exact Routine.occurs _ _ id i

theorem sorted (w : F) : Monotone (fun i => key.value w (sort key hn w i)) := by
  intro i j h
  rcases h.eq_or_lt with he|hl
  · rw [he]
  · exact sorted_le key (Routine.sorted _ w id) hl

def arrange (w : F) : Perm n :=
  (sort key hn w,sort (indices (K := K)) hn (sort key hn w))

theorem correct (w : F) : Correct (arrange key hn w) := by
  let p := arrange key hn w
  have ht : StrictMono (fun i => p.1 (p.2 i)) :=
    (sorted (indices (K := K)) hn (sort key hn w)).strictMono_of_injective
      ((bijective key hn w).1.comp (bijective _ _ _).1)
  have he : ∀ i, p.1 (p.2 i) = i := fun i => le_antisymm
    (ht.dual.id_le (OrderDual.toDual i)) (ht.id_le i)
  exact ⟨fun i => (bijective key hn w).1 (he _),he⟩

def sortCode : Build K (sort key hn) (1600*(levels n+1)*n) := by
  apply Build.limit
  · unfold sort
    exact (pair (atom .copy) (table (atom .snd))).seq
      (order key ⟨0,hn⟩ (levels n) hn (Nat.le_pow_clog (by decide) n)).code
  · ring_nf; omega

def arrangeCode : Build K (arrange key hn) (3300*(levels n+1)*n) := by
  apply Build.limit
  · exact (sortCode key hn).seq (pair (atom .copy) (sortCode indices hn))
  · ring_nf; omega

end WLMI.Ordering
end
