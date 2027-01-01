import WLMI.Language.Meter
import WLMI.Reduction.Gate
import WLMI.Algebra.Padding
import WLMI.Algebra.Batch

/-! # A sequential merge on two read-only arrays -/
noncomputable section
namespace WLMI.Reduce.Sort
open Model
variable {n m k : ℕ}

def before (w : Wt n) (i j : Fin n) := decide (rankKey w i ≤ rankKey w j)
def fetch (v : Fin m → Fin n) (a : ℕ) := (MM.inside m a).map v

theorem fetch_head (v : Fin m → Fin n) (a : ℕ) :
    fetch v a = ((List.ofFn v).drop a).head? := by
  rw [List.head?_drop,List.getElem?_ofFn]
  unfold fetch MM.inside
  split <;> rfl

abbrev Cursor := ℕ × ℕ

def choose (d : Fin n) (w : Wt n) (x y : Option (Fin n)) (c : Cursor) : Fin n × Cursor :=
  if (if x = none then false else if y = none then true else before w (x.getD d) (y.getD d))
  then (x.getD d,c.1+1,c.2) else (y.getD d,c.1,c.2+1)

def step (d : Fin n) (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n) (c : Cursor) :=
  choose d w (fetch v c.1) (fetch u c.2) c

def rest (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n) (c : Cursor) :=
  ((List.ofFn v).drop c.1).merge ((List.ofFn u).drop c.2) (before w)

theorem progress (d : Fin n) (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n)
    (c : Cursor) (h : rest w v u c ≠ []) :
    rest w v u c = (step d w v u c).1 :: rest w v u (step d w v u c).2 := by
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
      cases ht : before w x y <;> simp [choose,ht,← List.tail_drop,hx,hy]

theorem produce_rest (d : Fin n) (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n)
    (a : ℕ) (c : Cursor) (h : (rest w v u c).length = a) :
    List.ofFn (produce (step d w v u) a c) = rest w v u c := by
  induction a generalizing c with
  | zero => simp [List.length_eq_zero_iff.mp h]
  | succ a ih =>
    have he := progress d w v u c (by intro he; simp [he] at h)
    rw [he,List.length_cons,Nat.succ.injEq] at h
    rw [produce,List.ofFn_cons,ih _ h,← he]

def merge (d : Fin n) (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n) :=
  produce (step d w v u) (m+k) (0,0)

theorem merge_eq (d : Fin n) (w : Wt n) (v : Fin m → Fin n) (u : Fin k → Fin n) :
    List.ofFn (merge d w v u) = (List.ofFn v).merge (List.ofFn u) (before w) := by
  unfold merge
  rw [produce_rest _ _ _ _ _ _ (by simp [rest])]
  simp [rest]

def Sorted (w : Wt n) (v : Fin m → Fin n) :=
  (List.ofFn v).Pairwise (fun i j => before w i j = true)

theorem sorted_merge (d : Fin n) (w : Wt n) {v : Fin m → Fin n} {u : Fin k → Fin n}
    (hv : Sorted w v) (hu : Sorted w u) : Sorted w (merge d w v u) := by
  rw [Sorted,merge_eq]
  apply List.pairwise_merge _ _ _ _ hv hu
  · intro x y z
    simp only [before,decide_eq_true_eq]
    exact le_trans
  · intro a b; simp [before,le_total]

theorem sorted_le {w : Wt n} {v : Fin m → Fin n} (hv : Sorted w v)
    {i j : Fin m} (h : i < j) : rankKey w (v i) ≤ rankKey w (v j) := by
  have := List.pairwise_iff_getElem.mp hv i j (by simp) (by simp) h
  simpa [before] using this

end WLMI.Reduce.Sort
end

/-! # The verifier takes linear time in the two dictionaries -/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build Cert
variable {K X : Type} [Field K] [DecidableEq K] {r n a b c : ℕ}

def leastCode : Build K (fun z : Tab K r n × Wt r × Fin n => least z.1 z.2.1 z.2.2)
    (3+r*200) := by
  apply limit
  · unfold least; apply scanCode; scalar
  · norm_num; ring_nf; omega

abbrev Qry (K : Type) (r n : ℕ) := Pair K r n × Wt n × Prices r

def checkCode : Build K (fun z : Qry K r n => check z.1 z.2.1 z.2.2)
    (3+n*(200+r*400)) := by
  apply limit
  · unfold check
    apply everyCode
    unfold test
    apply getD
    · apply mapO
      · apply Build.seq (q := leastCode)
          (f := fun z : Qry K r n × Fin n => (z.1.1.1.1,z.1.2.2.1,z.2)); scalar
      · apply getD
        · apply mapO
          · apply Build.seq (q := leastCode)
              (f := fun z : (Qry K r n × Fin n) × Key × Fin r =>
                (z.1.1.1.2.1,z.1.1.2.2.2,z.1.2)); scalar
          · scalar
        · exact atom .yes
    · exact atom .yes
  · repeat rw [max_eq_right (by omega)]
    ring_nf; omega

def checkAt {S : X → Pair K r n} {w : X → Wt n} {p : X → Prices r}
    (ps : Build K S a) (pw : Build K w b) (pp : Build K p c) :
    Build K (fun x => check (S x) (w x) (p x))
      (a+(b+c+1)+1+(3+n*(200+r*400))) :=
  (ps.pair (pw.pair pp)).seq checkCode

def verifyCode : Build K (fun u : Wt n × ProofData K r n => verify u.1 u.2)
    (300+n*(1000+r*1600)) := by
  apply limit
  · unfold verify
    apply both
    · apply both
      · apply both
        · apply checkAt <;> scalar
        · apply checkAt
          · scalar
          · apply table; exact atom .one
          · scalar
      · apply checkAt <;> scalar
    · apply checkAt <;> scalar
  · norm_num
    repeat rw [max_eq_left (by omega)]
    ring_nf; omega

def verdict (w : Wt n) (z : ProofData K r n) :=
  if verify w z then Option.some (answer z) else none

def verdictCode : Build K (fun u : Wt n × ProofData K r n => verdict u.1 u.2)
    (2000*(n+1)*(r+1)) := by
  apply limit
  · unfold verdict
    apply branch
    · exact verifyCode
    · apply Build.some
      apply Build.seq (q := finishCode)
        (f := fun u : Wt n × ProofData K r n => (u.2.1.1.1.1.2,u.2.1.2.1.1.1.2))
      scalar
    · exact atom .nil
  · rw [max_eq_left (by omega)]
    ring_nf; omega

end WLMI.Reduce
end

/-! # Restriction and verification use only array and scalar instructions -/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build Cert
variable {K X : Type} [Field K] [DecidableEq K] {r n m s a b : ℕ}

def frontCode {i : X → Fin m} (p : Build K i a) (n : ℕ) :
    Build K (fun x => Fin.castAdd n (i x)) (a+2) := p.seq (atom .front)
def backCode {i : X → Fin n} (p : Build K i a) (m : ℕ) :
    Build K (fun x => Fin.natAdd m (i x)) (a+2) := p.seq (atom .back)
def sepCode {i : X → Fin (m+n)} (p : Build K i a) :
    Build K (fun x => finSumFinEquiv.symm (i x)) (a+2) := p.seq (atom .separate)

def leftCode (s : ℕ) : Build K (fun i : Fin r => left s i) 6 :=
  backCode (frontCode (atom .copy) _) _
def rightCode (s : ℕ) : Build K (fun i : Fin r => right s i) 6 :=
  backCode (backCode (atom .copy) _) _

abbrev Naming (n r s : ℕ) := (Fin s → Fin n) × Fin (Size r s)
def nameCode : Build K (fun z : Naming n r s => name z.1 z.2) 30 := by
  apply limit
  · refine' (casesS (K := K) (p := fun z : Naming n r s =>
        (finSumFinEquiv (m := s) (n := r+r)).symm z.2)
      (f := fun z i => Option.some (z.1 i))
      (g := fun _ _ => none) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · scalar
    · scalar
    · intro z; unfold name
      cases (finSumFinEquiv (m := s) (n := r+r)).symm z.2 <;> rfl
  · decide

def lookup {f : X → (Fin s → Fin n)} {e : X → Fin (Size r s)}
    (pf : Build K f a) (pe : Build K e b) :
    Build K (fun x => name (f x) (e x)) (a+b+1+30) := (pf.pair pe).seq nameCode

abbrev Sc (K : Type) (n r s : ℕ) := (Fin s → Fin n) × Tab K r n

def sideCode {idx : Fin r → Fin (Size r s)} (p : Build K idx 6) :
    Build K (fun z : Sc K n r s => side z.1 idx z.2) (1+r*(4+Size r s*120)) := by
  apply limit
  · apply table
    apply table
    dsimp only [side]
    apply getD
    · apply mapO
      · apply lookup <;> scalar
      · scalar
    · apply Build.cond
      · apply ntag
        · scalar
        · apply Build.seq (q := p) (f := fun z : (Sc K n r s × Fin r) × Fin (Size r s) => z.1.2)
          scalar
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; omega

abbrev Request (K : Type) (n r s : ℕ) := (Fin s → Fin n) × Input K r n
def restrictCode : Build K (fun z : Request K n r s => restrict z.1 z.2)
    (300*(Size r s+1)*(r+1)) := by
  apply limit
  · unfold restrict
    apply pair
    · apply Build.seq (q := sideCode (leftCode s))
        (f := fun z : Request K n r s => (z.1,z.2.1)); scalar
    · apply pair
      · apply Build.seq (q := sideCode (rightCode s))
          (f := fun z : Request K n r s => (z.1,z.2.2.1)); scalar
      · apply table
        unfold weight
        apply getD
        · apply mapO
          · apply lookup <;> scalar
          · scalar
        · scalar
  · norm_num; ring_nf; omega

def labelCode : Build K (fun z : (Fin s → Fin n) × Lab r (Size r s) => labels z.1 z.2)
    (1+r*70) := by
  apply limit
  · apply table
    dsimp only [labels]
    apply equal (f := fun z : ((Fin s → Fin n) × Lab r (Size r s)) × Fin r =>
      ((z.1.2 z.2).map (name z.1.1)).join)
    · apply join
      apply mapO
      · scalar
      · apply lookup <;> scalar
    · intro z; cases z.1.2 z.2 <;> rfl
  · norm_num; ring_nf; omega

def rowsCode {idx : Fin r → Fin (Size r s)} (p : Build K idx 6) :
    Build K (fun A : Tab K r (Size r s) => rows idx A) (1+r*(4+r*30)) := by
  apply limit
  · apply table
    apply table
    unfold rows
    apply Build.read
    · scalar
    · exact (atom .snd).seq p
  · ring_nf; omega

abbrev InSide (K : Type) (n r s : ℕ) := (Fin s → Fin n) × Tab K r n × Side K r (Size r s)
def dictionary {idx : Fin r → Fin (Size r s)} (p : Build K idx 6)
    (F : MM.Square) (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun z : InSide K n r s => (MM.mul (rows idx z.2.2.1) z.2.1,labels z.1 z.2.2.2))
      (50+r*(90+r*30)+MM.wideFactor F*n*r*MM.root r) := by
  apply limit
  · apply pair
    · apply Build.seq (q := MM.wide F hr hn)
        (f := fun z : InSide K n r s => (rows idx z.2.2.1,z.2.1))
      apply pair
      · apply Build.seq (q := rowsCode p) (f := fun z : InSide K n r s => z.2.2.1)
        scalar
      · scalar
    · apply Build.seq (q := labelCode)
        (f := fun z : InSide K n r s => (z.1,z.2.2.2)); scalar
  · ring_nf; omega

end WLMI.Reduce
end

/-! # A charged comparator, bounded access, and merge -/
noncomputable section
namespace WLMI.Reduce.Sort
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {m k n a b c : ℕ}

def cmpIndex {f g : X → Fin n} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x ≤ g x)) (a+b+1+2) :=
  (p.pair q).seq (atom .fle)

abbrev Compare (n : ℕ) := Wt n × Fin n × Fin n

def cmpCode : Build K (fun z : Compare n => before z.1 z.2.1 z.2.2) 100 := by
  apply limit
  · apply equal (f := fun z : Compare n =>
      if z.1 z.2.1 ≤ z.1 z.2.2 then
        if z.1 z.2.2 ≤ z.1 z.2.1 then decide (z.2.1 ≤ z.2.2) else true
      else false)
    · apply Build.cond
      · scalar
      · apply Build.cond
        · scalar
        · apply cmpIndex <;> scalar
        · exact atom .yes
      · exact atom .no
    · rintro ⟨w,i,j⟩
      simp only [before,rankKey]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Prod.Lex.le_iff,ofLex_toLex]
      rcases lt_trichotomy (w i) (w j) with h|h|h
      · simp [h,h.le,h.not_ge]
      · simp [h]
      · simp [h.not_ge,h.ne',h.not_gt]
  · decide

def compareAt {w : X → Wt n} {i j : X → Fin n} (p : Build K w a)
    (q : Build K i b) (s : Build K j c) :
    Build K (fun x => before (w x) (i x) (j x)) (a+(b+c+1)+1+100) :=
  (p.pair (q.pair s)).seq cmpCode

abbrev Draw (n : ℕ) := Wt n × Option (Fin n) × Option (Fin n) × Cursor
def chooseCode (d : Fin n) :
    Build K (fun z : Draw n => choose d z.1 z.2.1 z.2.2.1 z.2.2.2) 280 := by
  apply limit
  · unfold choose
    apply branch
    · apply Build.cond
      · scalar
      · exact atom .no
      · apply Build.cond
        · scalar
        · exact atom .yes
        · apply compareAt <;> scalar <;> exact atom (.index d)
    · scalar; exact atom (.index d)
    · scalar; exact atom (.index d)
  · decide

def fetchCode {v : X → Fin m → Fin n} {i : X → ℕ} (pv : Build K v a) (pi : Build K i b) :
    Build K (fun x => fetch (v x) (i x)) (a+b+20) := by
  apply limit
  · unfold fetch
    exact mapO (g := fun x j => v x j) (pi.seq (atom (.inside m)))
      (Build.read ((atom .fst).seq pv) (atom .snd))
  · rw [max_eq_right (by omega)]; omega

abbrev Two (n m k : ℕ) := Wt n × (Fin m → Fin n) × (Fin k → Fin n)
def stepCode (d : Fin n) :
    Build K (fun z : Two n m k × Cursor => step d z.1.1 z.1.2.1 z.1.2.2 z.2) 400 := by
  apply limit
  · unfold step
    apply Build.seq (q := chooseCode d)
      (f := fun z : Two n m k × Cursor =>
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
    Build K (fun z : Two n m k => merge d z.1 z.2.1 z.2.2) (7+(m+k)*403) :=
  (emit (g := fun z : Two n m k => step d z.1 z.2.1 z.2.2) (f := fun _ => (0,0)) (m+k)
    (pair (atom .nzero) (atom .nzero)) (stepCode d)).limit (by omega)

end WLMI.Reduce.Sort
end

/-! # Mergesort on arbitrary positive lengths by the costed merge, O(m log(2m)) -/
noncomputable section
namespace WLMI.Reduce.Sort
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n m t k u : ℕ}

abbrev OrderIn (n m : ℕ) := Wt n × (Fin m → Fin n)

structure Routine (K : Type) [Field K] [DecidableEq K] (n m t : ℕ) where
  out : Wt n → (Fin m → Fin n) → Fin m → Fin n
  code : Build K (fun z : OrderIn n m => out z.1 z.2) t
  sorted : ∀ w v, Sorted w (out w v)
  keeps : ∀ w v, (List.ofFn (out w v)).Perm (List.ofFn v)

def singleton : Routine K n 1 2 where
  out _ v := v
  code := atom .snd
  sorted := by intro w v; simp [Sorted,List.ofFn_succ]
  keeps := by intro w v; exact List.Perm.refl _

def fstHalf (v : Fin (m+k) → Fin n) : Fin m → Fin n :=
  fun i => v (Fin.castAdd k i)

def sndHalf (v : Fin (m+k) → Fin n) : Fin k → Fin n :=
  fun i => v (Fin.natAdd m i)

def combine (d : Fin n) (A : Routine K n m t) (B : Routine K n k u) :
    Routine K n (m+k) (40+t+u+(m+k)*430) where
  out w v := merge d w (A.out w (fstHalf v)) (B.out w (sndHalf v))
  sorted := fun w v => sorted_merge _ _ (A.sorted _ _) (B.sorted _ _)
  keeps := by
    intro w v
    rw [merge_eq]
    refine List.merge_perm_append (before w) |>.trans ?_
    rw [List.ofFn_add (f := v)]
    exact (A.keeps w (fstHalf v)).append (B.keeps w (sndHalf v))
  code := by
    apply limit
    · apply Build.seq (q := mergeCode d) (f := fun z : OrderIn n (m+k) =>
        (z.1,A.out z.1 (fstHalf z.2),B.out z.1 (sndHalf z.2)))
      apply pair
      · scalar
      · apply pair
        · apply Build.seq (q := A.code)
            (f := fun z : OrderIn n (m+k) => (z.1,fstHalf z.2))
          apply pair
          · scalar
          · apply table; unfold fstHalf; apply Build.read
            · scalar
            · apply frontCode; scalar
        · apply Build.seq (q := B.code)
            (f := fun z : OrderIn n (m+k) => (z.1,sndHalf z.2))
          apply pair
          · scalar
          · apply table; unfold sndHalf; apply Build.read
            · scalar
            · apply backCode; scalar
    · ring_nf; omega

def Routine.loosen (A : Routine K n m t) (h : t ≤ u) : Routine K n m u :=
  ⟨A.out,A.code.limit h,A.sorted,A.keeps⟩

def order (d : Fin n) (a : ℕ) (hp : 0 < m) (hm : m ≤ 2^a) :
    Routine K n m (500*(a+1)*m) := by
  induction a generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h : m = 1 := by omega
    subst m
    exact singleton.loosen (by decide)
  | succ a ih =>
    by_cases h : m = 1
    · subst m
      exact singleton.loosen (by simp; omega)
    · rw [pow_succ] at hm
      let u := m/2
      let v := m-u
      have eu : 0 < u := by unfold u; omega
      have ev : 0 < v := by unfold v u; omega
      have hu : u ≤ 2^a := by unfold u; omega
      have hv : v ≤ 2^a := by unfold v u; omega
      have he : m = u+v := by unfold v u; omega
      let p := combine d (ih eu hu) (ih ev hv)
      rw [he]
      apply p.loosen
      ring_nf
      omega

theorem Routine.occurs (A : Routine K n m t) (w : Wt n) (v : Fin m → Fin n) (i : Fin m) :
    ∃ j, A.out w v j = v i :=
  List.mem_ofFn.mp ((A.keeps w v).mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))

end WLMI.Reduce.Sort
end
