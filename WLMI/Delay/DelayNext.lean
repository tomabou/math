import WLMI.Delay.DelayVector
import WLMI.Language.StackCost

/-! # Read a pending row or column without forming the two products -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

abbrev AtRow (K : Type) (r n k l : ℕ) := Box K r n k l × Fin r
abbrev AtCol (K : Type) (r n k l : ℕ) := Box K r n k l × Fin n

def leftSlice : Build K (fun z : AtRow K r n k l => z.1.U.row z.2) (1+k*190) := by
  apply Build.limit
  · apply table
    apply Build.seq (q := entryL)
      (f := fun z : AtRow K r n k l × Fin k => (z.1.1.A,z.1.2,z.1.1.items z.2))
    unfold Box.A Box.items; scalar
  · ring_nf; omega

def rightSlice : Build K (fun z : AtCol K r n k l => z.1.V.col z.2) (1+k*100) := by
  apply Build.limit
  · apply table
    apply Build.seq (q := entryR)
      (f := fun z : AtCol K r n k l × Fin k => (z.1.1.A,z.1.2,z.1.1.items z.2))
    unfold Box.A Box.items; scalar
  · ring_nf; omega

def leftTable : Build K (fun z : Box K r n k l => z.U) (1+r*(4+k*190)) := by
  apply Build.limit
  · apply fill
    apply Build.seq (q := entryL)
      (f := fun z : (Box K r n k l × Fin r) × Fin k => (z.1.1.A,z.1.2,z.1.1.items z.2))
    unfold Box.A Box.items; scalar
  · ring_nf; omega

def rightTable : Build K (fun z : Box K r n k l => z.V) (1+k*(4+n*100)) := by
  apply Build.limit
  · apply fill
    apply Build.seq (q := entryR)
      (f := fun z : (Box K r n k l × Fin k) × Fin n => (z.1.1.A,z.2,z.1.1.items z.1.2))
    unfold Box.A Box.items; scalar
  · ring_nf; omega

def queryBill (k l : ℕ) := 100+300*k+10*l+120*k*l

def leftQuery : Build K (fun z : AtRow K r n k l => z.1.P.row z.2) (queryBill k l) := by
  apply Build.limit
  · apply equal (f := fun z : AtRow K r n k l =>
      (z.1.P₀.row z.2) + vecMul (vecMul (z.1.U.row z.2) z.1.L) z.1.W)
    · apply Build.seq (q := vplus) (f := fun z : AtRow K r n k l =>
        (z.1.P₀.row z.2,vecMul (vecMul (z.1.U.row z.2) z.1.L) z.1.W))
      apply pair
      · apply getRow
        · unfold Box.P₀; scalar
        · scalar
      · exact (pair ((pair leftSlice (proj₁ (proj₂ (proj₂ (proj₂ (atom .fst)))))).seq rightVec)
          (proj₂ (proj₂ (proj₂ (proj₂ (atom .fst)))))).seq rightVec
    · intro z; rw [vecMul_vecMul]; rfl
  · unfold queryBill; ring_nf; omega

def rightQuery : Build K (fun z : AtCol K r n k l => z.1.Q.col z.2) (queryBill k l) := by
  apply Build.limit
  · apply equal (f := fun z : AtCol K r n k l =>
      (z.1.Q₀.col z.2) + z.1.L.mulVec (z.1.W.mulVec (z.1.V.col z.2)))
    · apply Build.seq (q := vplus) (f := fun z : AtCol K r n k l =>
        (z.1.Q₀.col z.2,z.1.L.mulVec (z.1.W.mulVec (z.1.V.col z.2))))
      apply pair
      · exact (pair (proj₂ (proj₁ (proj₂ (proj₂ (atom .fst))))) (atom .snd)).seq getCol
      · exact (pair (proj₁ (proj₂ (proj₂ (proj₂ (atom .fst)))))
          ((pair (proj₂ (proj₂ (proj₂ (proj₂ (atom .fst))))) rightSlice).seq leftVec)).seq leftVec
    · intro z; rw [mulVec_mulVec]; rfl
  · unfold queryBill; ring_nf; omega

abbrev CellIn (K : Type) (r n k l : ℕ) := Box K r n k l × Fin r × Fin n

def inspect : Build K (fun z : CellIn K r n k l => z.1.out z.2.1 z.2.2)
    (100+queryBill k l+160*k) := by
  apply Build.limit
  · apply kadd (f := fun z : CellIn K r n k l => z.1.A z.2.1 z.2.2)
      (g := fun z => z.1.P.row z.2.1 ⬝ᵥ z.1.V.col z.2.2)
    · unfold Box.A; apply cell <;> scalar
    · exact (pair ((pair (atom .fst) (proj₁ (atom .snd))).seq leftQuery)
        ((pair (atom .fst) (proj₂ (atom .snd))).seq rightSlice)).seq dotCode
  · ring_nf; omega

end WLMI.Delay
end

/-! # A costed push uses only two slices, one scalar and small tables -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

abbrev PushIn (K : Type) (r n k l : ℕ) := Box K r n k l × Fin k × Fin l × Fin r × Fin n

def push (z : Box K r n k l) (u : Fin k) (v : Fin l) (i : Fin r) (e : Fin n) :=
  attach z u v i e (z.P.row i) (z.Q.col e) (z.out i e)

theorem push_ok {z : Box K r n k l} {s t : ℕ} {A : Mat K r n} {u : Fin k} {v : Fin l}
    (h : Ready z s t A) (hu : u.val = s) (hv : v.val = t) (i : Fin r) (e : Fin n) :
    Ready (push z u v i e) (s+1) (t+1) (Matrix.of (pivot A i e)) := by
  rw [push,Box.out,h.left]
  exact attach_ok h hu hv

def coeffCode : Build K (@coefficient K _) 9 :=
  ksub (atom .kzero) ((atom .copy).seq (atom .kinv))
def diagCode : Build K (@diagonal K _ _) 20 := by
  apply Build.limit
  · unfold diagonal
    apply Build.cond
    · scalar
    · exact ksub (atom .kzero) (atom .kone)
    · exact (atom .copy).seq (atom .kinv)
  · decide

def alphaCode : Build K (fun z : Vec K k × Fin k × K => alpha z.1 z.2.1 z.2.2)
    (1+k*80) := by
  apply Build.limit
  · apply table; unfold alpha; apply kadd
    · scalar
    · apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; omega

def betaCode : Build K (fun z : Vec K k × Fin k => beta z.1 z.2) (1+k*60) := by
  apply Build.limit
  · apply table; unfold beta; apply kadd
    · scalar
    · apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; omega

def enlargeCode : Build K (fun z : Box K r n k l × Fin k × Item K r n => enlarge z.1 z.2.1 z.2.2)
    (60+k*60) := by
  apply Build.limit
  · unfold enlarge Box.A Box.items
    apply pair
    · scalar
    · apply pair
      · apply Build.replace <;> scalar
      · scalar
  · omega

abbrev Change (K : Type) (r n k l : ℕ) := Box K r n k l × Fin l × Vec K k × Vec K k

def amendCode : Build K (fun z : Change K r n k l => amend z.1 z.2.1 z.2.2.1 z.2.2.2)
    (120+4*k+4*l+200*k*l) := by
  apply Build.limit
  · unfold amend Box.A Box.items Box.P₀ Box.Q₀ Box.L Box.W
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply pair
        · scalar
        · apply pair
          · apply Build.seq (q := putCol)
              (f := fun z : Change K r n k l => (z.1.2.2.2.1,z.2.1,z.2.2.1)); scalar
          · apply Build.seq (q := putRow)
              (f := fun z : Change K r n k l => (z.1.2.2.2.2,z.2.1,z.2.2.2)); scalar
  · ring_nf; omega

abbrev WithCell (K : Type) (r n k l : ℕ) := PushIn K r n k l × K

def writeCode : Build K (fun z : WithCell K r n k l =>
    attach z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2
      (z.1.1.P.row z.1.2.2.2.1) (z.1.1.Q.col z.1.2.2.2.2) z.2)
    (600+k*210+4*l+200*k*l+2*queryBill k l) := by
  apply Build.limit
  · apply Build.seq (q := amendCode) (f := fun z : WithCell K r n k l =>
      (enlarge z.1.1 z.1.2.1 (z.1.2.2.2.1,z.1.2.2.2.2,coefficient z.2,diagonal z.2),
       z.1.2.2.1,alpha (z.1.1.Q.col z.1.2.2.2.2) z.1.2.1 (coefficient z.2),
       beta (z.1.1.P.row z.1.2.2.2.1) z.1.2.1))
    apply pair
    · apply Build.seq (q := enlargeCode) (f := fun z : WithCell K r n k l =>
        (z.1.1,z.1.2.1,z.1.2.2.2.1,z.1.2.2.2.2,coefficient z.2,diagonal z.2))
      scalar
      · exact (atom .snd).seq coeffCode
      · exact (atom .snd).seq diagCode
    · apply pair
      · scalar
      · apply pair
        · apply Build.seq (q := alphaCode) (f := fun z : WithCell K r n k l =>
            (z.1.1.Q.col z.1.2.2.2.2,z.1.2.1,coefficient z.2))
          apply pair
          · apply Build.seq (q := rightQuery)
              (f := fun z : WithCell K r n k l => (z.1.1,z.1.2.2.2.2)); scalar
          · apply pair
            · scalar
            · exact (atom .snd).seq coeffCode
        · apply Build.seq (q := betaCode) (f := fun z : WithCell K r n k l =>
            (z.1.1.P.row z.1.2.2.2.1,z.1.2.1))
          apply pair
          · apply Build.seq (q := leftQuery)
              (f := fun z : WithCell K r n k l => (z.1.1,z.1.2.2.2.1)); scalar
          · scalar
  · ring_nf; omega

def pushBill (k l : ℕ) := 1500*(k+1)*(l+1)

def pushCode : Build K (fun z : PushIn K r n k l => push z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (pushBill k l) := by
  apply Build.limit
  · apply Build.seq (q := writeCode) (f := fun z : PushIn K r n k l =>
      (z,z.1.out z.2.2.2.1 z.2.2.2.2))
    apply pair
    · scalar
    · apply Build.seq (q := Delay.inspect)
        (f := fun z : PushIn K r n k l => (z.1,z.2.2.2.1,z.2.2.2.2)); scalar
  · unfold queryBill pushBill; ring_nf; omega

end WLMI.Delay
end

/-! # Saving the small products and flushing the whole table -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}
variable {p q h : ℕ}

def blankBill (r n k l : ℕ) := 100*(r+n+l+1)*(k+1)

def freshCode : Build K (fun A : Mat K r n => fresh k l A) (blankBill r n k l) := by
  apply Build.limit
  · exact pair (atom .copy) (pair (table (atom .nil))
      (pair (pair zeroCode zeroCode) (pair zeroCode zeroCode)))
  · unfold blankBill; ring_nf; omega

def patchCode (M : MM.Product K k k l h) :
    Build K (fun z : Box K r n k l => z.L*z.W) (h+20) := by
  apply Build.limit
  · exact times M (proj₁ (proj₂ (proj₂ (atom .snd)))) (proj₂ (proj₂ (proj₂ (atom .snd))))
  · omega

def saveBill (r n k l h p q : ℕ) := 1000*(r+n+l+1)*(k+1)+2*h+p+q

def checkpointCode (M : MM.Product K k k l h)
    (P : MM.Product K r k k p) (Q : MM.Product K k n k q) :
    Build K (fun z : Box K r n k l => save z) (saveBill r n k l h p q) := by
  apply Build.limit
  · unfold save Box.P Box.Q
    apply pair
    · exact atom .fst
    · apply pair
      · exact proj₁ (atom .snd)
      · apply pair
        · apply pair
          · exact plus (proj₁ (proj₁ (proj₂ (atom .snd)))) (times P leftTable (patchCode M))
          · exact plus (proj₂ (proj₁ (proj₂ (atom .snd)))) (times Q (patchCode M) rightTable)
        · exact pair zeroCode zeroCode
  · unfold saveBill; ring_nf; omega

def flushBill (r n k l h p t : ℕ) := 1000*(r+n+l+1)*(k+1)+100*(r+1)*(n+1)+h+p+t

def flushCode (M : MM.Product K k k l h)
    (P : MM.Product K r k k p) (B : MM.Product K r n k t) :
    Build K (fun z : Box K r n k l => flush z) (flushBill r n k l h p t) := by
  apply Build.limit
  · apply Build.seq (q := freshCode)
      (f := fun z : Box K r n k l => z.out)
    unfold Box.out Box.P
    apply plus (atom .fst)
    exact times B (plus (proj₁ (proj₁ (proj₂ (atom .snd))))
      (times P leftTable (patchCode M))) rightTable
  · unfold flushBill blankBill; ring_nf; omega

end WLMI.Delay
end

/-! # The two counters and an amortized cost invariant -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

abbrev Store (K : Type) (r n k l : ℕ) := Box K r n k l × Fin k × Fin l

def Active (z : Store K r n k l) (A : Mat K r n) := Ready z.1 z.2.1.val z.2.2.val A

def last (i : Fin k) := decide (i.val+1 = k)
def advance (i : Fin k) := (MM.inside k (i.val+1)).getD i
def reset (i : Fin k) : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩

def next (z : Store K r n k l) (i : Fin r) (e : Fin n) : Store K r n k l :=
  let w := push z.1 z.2.1 z.2.2 i e
  if last z.2.1 then (flush w,reset z.2.1,reset z.2.2)
  else if last z.2.2 then (save w,advance z.2.1,reset z.2.2)
  else (w,advance z.2.1,advance z.2.2)

variable {z : Store K r n k l} {A : Mat K r n}

theorem advanced {u : Fin k} (h : ¬ last u = true) : (advance u).val = u.val+1 := by
  have h' := of_decide_eq_false (show decide (u.val+1=k) = false from Bool.eq_false_iff.mpr h)
  have hu : u.val+1 < k := by omega
  simp [advance,MM.inside,hu]

theorem Active.next (h : Active z A) (i : Fin r) (e : Fin n) :
    Active (Delay.next z i e) (Matrix.of (pivot A i e)) := by
  have hp := push_ok (u := z.2.1) (v := z.2.2) h rfl rfl i e
  unfold Delay.next Active
  dsimp only
  split
  · exact hp.flush
  · rename_i hs
    split
    · simp only [advanced hs]; exact hp.save
    · rename_i ht; simp only [advanced hs,advanced ht]; exact hp

omit [Field K] [DecidableEq K] in
theorem last_val (u : Fin k) (h : last u = true) : u.val+1 = k := of_decide_eq_true h

theorem unchanged (z : Store K r n k l) (i : Fin r) (e : Fin n) (h : ¬ last z.2.1 = true) :
    (next z i e).1.A = z.1.A := by
  simp only [next,ite_eq_right h]
  split <;> rfl

/-- Reserve c per future checkpoint and d per future full flush. -/
def credit (z : Store K r n k l) (c d : ℕ) := z.2.1.val*d+z.2.2.val*c

def fee (z : Store K r n k l) (small big : ℕ) :=
  if last z.2.1 then big else if last z.2.2 then small else 0

omit [Field K] [DecidableEq K] in
theorem extra (z : Store K r n k l) (a b c : ℕ) :
    fee z a b + (if last z.2.1 then c else 0) = fee z a (b+c) := by
  unfold fee; split <;> simp

theorem amortize (z : Store K r n k l) (i : Fin r) (e : Fin n)
    {small big c d : ℕ} (hs : small ≤ l*c) (hb : big ≤ k*d) :
    fee z small big + credit (next z i e) c d ≤ c+d+credit z c d := by
  unfold fee credit
  simp only [next]
  by_cases hx : last z.2.1 = true
  · simp only [hx,ite_true,reset,Nat.zero_mul]
    rw [← last_val _ hx,Nat.succ_mul] at hb; omega
  · simp only [ite_eq_right hx]
    by_cases hy : last z.2.2 = true
    · simp only [hy,ite_true,reset,Nat.zero_mul,advanced hx,Nat.succ_mul]
      rw [← last_val _ hy,Nat.succ_mul] at hs; omega
    · simp only [ite_eq_right hy,advanced hx,advanced hy,Nat.succ_mul]; omega

def start (hk : 0 < k) (hl : 0 < l) (A : Mat K r n) : Store K r n k l :=
  (fresh k l A,⟨0,hk⟩,⟨0,hl⟩)

omit [DecidableEq K] in
theorem start_active (hk : 0 < k) (hl : 0 < l) (A : Mat K r n) :
    Active (start hk hl A) A := fresh_ready _

def lastCode : Build K (@last k) 20 := by
  apply Build.limit
  · exact nEq (nadd (atom .val) (atom .oneNat)) (natural k)
  · decide

def advanceCode : Build K (@advance k) 20 := by
  apply Build.limit
  · exact getD ((nadd (atom .val) (atom .oneNat)).seq (atom (.inside k))) (atom .copy)
  · decide

def resetCode (hk : 0 < k) : Build K (@reset k) 2 := atom (.index ⟨0,hk⟩)

def startCode (hk : 0 < k) (hl : 0 < l) :
    Build K (fun A : Mat K r n => start hk hl A) (blankBill r n k l+6) :=
  pair freshCode (pair (atom (.index ⟨0,hk⟩)) (atom (.index ⟨0,hl⟩)))

end WLMI.Delay
end

/-! # Certified command for a single delayed update -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

def firstTest : Build K (fun z : Store K r n k l => last z.2.1) 24 :=
  (proj₁ (atom .snd)).seq lastCode

def secondTest : Build K (fun z : Store K r n k l => last z.2.2) 24 :=
  (proj₂ (atom .snd)).seq lastCode

def retain (z : Store K r n k l) : Store K r n k l :=
  (z.1,advance z.2.1,advance z.2.2)

def retainCode : Build K (@retain K r n k l) 52 :=
  pair (atom .fst) (pair ((proj₁ (atom .snd)).seq advanceCode)
    ((proj₂ (atom .snd)).seq advanceCode))

def revise (z : Store K r n k l) : Store K r n k l :=
  (save z.1,advance z.2.1,reset z.2.2)

def rebuild (z : Store K r n k l) : Store K r n k l :=
  (flush z.1,reset z.2.1,reset z.2.2)

def bump (z : Store K r n k l) : Store K r n k l :=
  if last z.2.1 then rebuild z else if last z.2.2 then revise z else retain z

variable {p q h : ℕ} (hk : 0 < k) (hl : 0 < l)
  (M : MM.Product K k k l h) (P : MM.Product K r k k p) (Q : MM.Product K k n k q)
  (B : MM.Product K r n k t)

def reviseCode (hl : 0 < l) : Build K (@revise K _ r n k l)
    (saveBill r n k l h p q+34) := by
  apply Build.limit
  · exact pair ((atom .fst).seq (checkpointCode M P Q))
      (pair ((proj₁ (atom .snd)).seq advanceCode) ((proj₂ (atom .snd)).seq (resetCode hl)))
  · omega

def rebuildCode (hk : 0 < k) (hl : 0 < l) : Build K (@rebuild K _ r n k l)
    (flushBill r n k l h p t+16) := by
  apply Build.limit
  · exact pair ((atom .fst).seq (flushCode M P B))
      (pair ((proj₁ (atom .snd)).seq (resetCode hk)) ((proj₂ (atom .snd)).seq (resetCode hl)))
  · omega

def bumpCode (hk : 0 < k) (hl : 0 < l) : Meter K (@bump K _ r n k l)
    (fun z => 120+fee z (saveBill r n k l h p q) (flushBill r n k l h p t)) := by
  apply (Meter.branch firstTest (rebuildCode M P B hk hl).meter
    (Meter.branch secondTest (reviseCode M P Q hl).meter retainCode.meter)).weaken
  intro z; unfold fee; split
  · omega
  · split <;> omega

abbrev Input (K : Type) (r n k l : ℕ) := Store K r n k l × Fin r × Fin n

def perform : Build K (fun z : Input K r n k l =>
    (push z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2,z.1.2)) (60+pushBill k l) := by
  apply Build.limit
  · apply pair
    · apply Build.seq (q := pushCode)
        (f := fun z : Input K r n k l => (z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2)); scalar
    · scalar
  · omega

def baseFee (k l : ℕ) := 180+pushBill k l

def nextCode (hk : 0 < k) (hl : 0 < l) :
    Meter K (fun z : Input K r n k l => next z.1 z.2.1 z.2.2)
      (fun z => baseFee k l+fee z.1 (saveBill r n k l h p q) (flushBill r n k l h p t)) := by
  apply (perform.meter.seq (bumpCode M P Q B hk hl)).weaken
  intro z; dsimp only [fee,baseFee]; omega

end WLMI.Delay
end
