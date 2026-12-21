import WLMI.Arrays.Bisect

/-! # Ranking all endpoints without a quadratic loop -/
noncomputable section
namespace WLMI.Ranks
open Model Model.Build WLMI.Ordering Layer
variable {K : Type} [Field K] [DecidableEq K] {n m h : ℕ}

abbrev Keys (n : ℕ) := Fin n → Priority
abbrev Arg (n : ℕ) := Keys n × (Fin n → Fin n) × Priority

def cmp : Comparator K (Keys n) Priority n where
  value v := v
  code := by
    apply Build.limit
    · apply ((pair (Build.read (atom .fst) (atom .snd).proj₂)
        (Build.read (atom .fst) (atom .snd).proj₁)).seq prevTest).bn.equal
      intro z; apply Bool.eq_iff_iff.mpr; simp
    · decide

def earlier (z : Arg n) (i : Fin n) := decide (z.1 (z.2.1 i) < z.2.2)
def earlierCode : Build K (fun z : Arg n × Fin n => earlier z.1 z.2) 110 := by
  apply Build.limit
  · exact (pair (Build.read (atom .fst).proj₁
      (Build.read (atom .fst).proj₂.proj₁ (atom .snd))) (atom .fst).proj₂.proj₂).seq prevTest
  · decide

def total (z : Arg n) (h : ℕ) := Bisect.lower (earlier z) h
def totalCode (h : ℕ) : Build K (fun z : Arg n => total z h) (7+(h+1)*210) :=
  Bisect.code (F := earlier) earlierCode h

theorem total_ok (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (hh : n ≤ 2^h)
    (v : Keys n) (s : Priority) :
    total (v,sort (cmp (K := K)) hn v,s) h = preceding v s := by
  apply Bisect.lower_ok (preceding_le _ _) _ hh
  intro i
  unfold earlier
  rw [decide_eq_true_eq]
  exact Bisect.sorted_iff (bijective _ hn v) (sorted (cmp (K := K)) hn v) s i

def tableFee (m n h : ℕ) := 3000*(m+n+1)*(h+1)

def countCode (hn : 0 < n) (hh : n ≤ 2^h) :
    Build K (fun z : Keys n × Keys m => fun i => preceding z.1 (z.2 i)) (tableFee m n h) := by
  apply Build.limit
  · apply (share (f := fun z : Keys n × Keys m => sort (cmp (K := K)) hn z.1)
      (g := fun z p i => total (z.1,p,z.2 i) h)
      ((atom .fst).seq (sortCode cmp hn))
      (table ((pair (atom .fst).proj₁.proj₁
        (pair (atom .fst).proj₂ (Build.read (atom .fst).proj₁.proj₂ (atom .snd)))).seq
          (totalCode h)))).equal
    intro z; funext i; exact total_ok K hn hh _ _
  · have hl : levels n ≤ h := Nat.clog_le_of_le_pow hh
    have hu := Nat.mul_le_mul_right n hl
    unfold tableFee; ring_nf at hu ⊢; omega

def rowFee (n h : ℕ) := 10000*(n+1)*(h+1)
def rowCode (hn : 0 < n) (hh : n ≤ 2^h) (m : ℕ) :
    Build K (fun z : Keys n × Keys n => newRow m z.1 z.2) (rowFee n h) := by
  apply Build.limit
  · apply Build.seq (p := countCode hn hh)
      (g := fun z : Height n => fun i => Layer.floor n m + 2*z i + 1)
    apply table; apply nadd
    · exact nadd (natural _) ((pair (natural 2) (Build.read (atom .fst) (atom .snd))).seq (atom .nmul))
    · exact atom .oneNat
  · unfold rowFee tableFee; ring_nf; omega

def columnFee (n m h : ℕ) := 5000*(n+m+1)*(h+1)
def columnCode (hn : 0 < n) (hh : n ≤ 2^h) (hm : 0 < m) (hu : m ≤ 2^h) :
    Build K (fun z : CR n m => newCol z.1 z.2.1 z.2.2) (columnFee n m h) := by
  let T := Buffer.balanced (K := K) (X := Option (Fin n)) h hm hu
  apply Build.limit
  · apply Build.seq (p := pair ((atom .fst).seq (Scatter.code T)) ((atom .snd).seq (countCode hn hh)))
      (g := fun z : Lab m n × Height m => fun e =>
        if z.1 e = none then Layer.floor n m + 2*z.2 e else 0)
    apply table; apply Build.cond
    · scalar
    · exact nadd (natural _) ((pair (natural 2)
        (Build.read (atom .fst).proj₂ (atom .snd))).seq (atom .nmul))
    · exact atom .nzero
  · unfold columnFee Scatter.cost tableFee; norm_num; ring_nf; omega

end WLMI.Ranks
