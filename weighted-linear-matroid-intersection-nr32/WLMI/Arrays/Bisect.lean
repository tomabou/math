import WLMI.Distances.PortalCode

/-! # Compiled lower bounds on a monotone predicate -/
noncomputable section
namespace WLMI.Bisect
open Model Model.Build Finset
variable {K X B : Type} [Field K] [DecidableEq K] {a n h : ℕ}

def test (f : Fin n → Bool) (i : ℕ) : Bool :=
  match MM.inside n i with
  | none => false
  | Option.some j => f j

def jump (f : Fin n → Bool) (h u : ℕ) :=
  if test f (u+2^h-1) then u+2^h else u

def search (f : Fin n → Bool) : ℕ → ℕ → ℕ
  | 0,u => u
  | h+1,u => search f h (jump f h u)

theorem test_ok {f : Fin n → Bool} {p : ℕ} (hp : p ≤ n)
    (hf : ∀ i, f i = true ↔ i.val < p) (i : ℕ) :
    test f i = true ↔ i < p := by
  by_cases h : i < n
  · simp [test,MM.inside,h,hf]
  · simp [test,MM.inside,h,show ¬ i < p by omega]

theorem search_ok {f : Fin n → Bool} {p : ℕ} (hp : p ≤ n)
    (hf : ∀ i, f i = true ↔ i.val < p) {u : ℕ} (hu : u ≤ p) (hv : p < u+2^h) :
    search f h u = p := by
  induction h generalizing u with
  | zero => rw [search]; simp only [pow_zero] at hv; omega
  | succ h ih =>
    rw [search]
    rw [pow_succ] at hv
    have : 0 < 2^h := by positivity
    unfold jump; simp only [test_ok hp hf]
    split <;> apply ih <;> omega

def lower (f : Fin n → Bool) (h : ℕ) := search f (h+1) 0

theorem lower_ok {f : Fin n → Bool} {p : ℕ} (hp : p ≤ n)
    (hf : ∀ i, f i = true ↔ i.val < p) (hn : n ≤ 2^h) : lower f h = p := by
  apply search_ok hp hf (Nat.zero_le _)
  have : 0 < 2^h := by positivity
  rw [pow_succ]; omega

theorem count_iff (P : Fin n → Prop) [DecidablePred P]
    (hc : ∀ i j, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ i.val < #(univ.filter P) := by
  constructor
  · intro hi
    have ha : Iic i ⊆ univ.filter P :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,hc j i (mem_Iic.mp hj) hi⟩
    have hb := card_le_card ha
    rw [Fin.card_Iic] at hb
    exact hb
  · contrapose!
    intro hi
    have ha : univ.filter P ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! hn
      exact hi (hc i j hn (mem_filter.mp hj).2)
    exact (card_le_card ha).trans_eq (Fin.card_Iio i)

variable [LinearOrder B]
theorem sorted_iff {v : Fin n → B} {f : Fin n → Fin n}
    (hb : Function.Bijective f) (hm : Monotone fun i => v (f i)) (t : B) (i : Fin n) :
    v (f i) < t ↔ i.val < #(univ.filter fun j => v j < t) := by
  have he : #(univ.filter fun j => v (f j) < t) = #(univ.filter fun j => v j < t) := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp (Equiv.ofBijective f hb) (fun j => if v j < t then 1 else 0)
  rw [← he]
  exact count_iff (fun j => v (f j) < t) (fun _ _ h h' => (hm h).trans_lt h') _

variable {F : X → Fin n → Bool}
def testCode (p : Build K (fun z : X × Fin n => F z.1 z.2) a) :
    Build K (fun z : X × ℕ => test (F z.1) z.2) (30+a) := by
  apply Build.limit
  · apply (casesO (p := fun z : X × ℕ => MM.inside n z.2)
      (f := fun _ => false) (g := fun z i => F z.1 i)
      ((atom .snd).seq (atom (.inside n))) (atom .no)
      ((pair (atom .fst).proj₁ (atom .snd)).seq p)).equal
    intro z; unfold test; cases MM.inside n z.2 <;> rfl
  · omega

def jumpCode (p : Build K (fun z : X × Fin n => F z.1 z.2) a) (h : ℕ) :
    Build K (fun z : X × ℕ => (z.1,jump (F z.1) h z.2)) (100+a) := by
  apply Build.limit
  · unfold jump
    let r : Build K (fun z : X × ℕ => z.2+2^h) 9 := nadd (atom .snd) (natural (2^h))
    apply pair (atom .fst)
    apply branch
    · exact (pair (atom .fst) ((pair r (atom .oneNat)).seq (atom .nsub))).seq (testCode p)
    · exact r
    · exact atom .snd
  · omega

def searchCode (p : Build K (fun z : X × Fin n => F z.1 z.2) a) (h : ℕ) :
    Build K (fun z : X × ℕ => search (F z.1) h z.2) (2+h*(100+a)) := by
  induction h with
  | zero => exact (atom .snd).limit (by simp)
  | succ h ih =>
    apply Build.limit
    · exact (jumpCode p h).seq ih
    · rw [Nat.succ_mul]; omega

def code (p : Build K (fun z : X × Fin n => F z.1 z.2) a) (h : ℕ) :
    Build K (fun x => lower (F x) h) (7+(h+1)*(100+a)) := by
  apply Build.limit
  · exact (pair (atom .copy) (atom .nzero)).seq (searchCode p (h+1))
  · omega

end WLMI.Bisect
