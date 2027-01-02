import NR53.Argmax
import NR53.FixedLogic

/-! Two array operations for the rectangular scan. A bucket records
one checked witness per integer key. Repainting replaces a prefix
of an existing array, retaining the other entries. -/
set_option autoImplicit false
namespace NR53
variable {F Y X : Type} [Field F] [DecidableEq F]

def bucket (key : ℕ → ℕ) (take : ℕ → Bool) :=
  scan (fun _ => 0) (fun i a => if take i then store a (key i) (i+1) else a)

def paint (a : Mem Y) (f : ℕ → Y) :=
  scan a (fun i b => store b i (f i))

theorem bucket_good (key : ℕ → ℕ) (take : ℕ → Bool) (n k : ℕ) :
    (bucket key take n k = 0 ∧ ∀ i < n, take i → key i ≠ k) ∨
    ∃ i < n, take i ∧ key i = k ∧ bucket key take n k = i+1 := by
  induction n with
  | zero => exact Or.inl ⟨rfl,by simp⟩
  | succ n ih =>
    by_cases p : take n ∧ key n = k
    · exact Or.inr ⟨n,Nat.lt_succ_self n,p.1,p.2,by simp [bucket,scan,p.1,p.2]⟩
    have e : bucket key take (n+1) k = bucket key take n k := by
      by_cases h : take n
      · simp [bucket,scan,h,store_other _ _ (Ne.symm (show key n ≠ k from fun q => p ⟨h,q⟩))]
      · simp [bucket,scan,h]
    rw [e]
    rcases ih with ⟨v,u⟩|⟨i,a,b,c,m⟩
    · refine Or.inl ⟨v,?_⟩
      intro j h t
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
      · exact fun q => p ⟨t,q⟩
      · exact u _ l t
    · exact Or.inr ⟨i,Nat.lt_succ_of_lt a,b,c,m⟩

theorem bucket_iff {key : ℕ → ℕ} {take : ℕ → Bool} {n k : ℕ} :
    bucket key take n k ≠ 0 ↔ ∃ i < n, take i ∧ key i = k := by
  rcases bucket_good key take n k with ⟨v,u⟩|⟨i,a,b,c,m⟩
  · exact ⟨fun h => (h v).elim,by rintro ⟨i,a,b,c⟩; exact (u i a b c).elim⟩
  · exact ⟨fun _ => ⟨i,a,b,c⟩,fun _ => by rw [m]; omega⟩

theorem paint_apply (a : Mem Y) (f : ℕ → Y) (n j : ℕ) :
    paint a f n j = if j < n then f j else a j := by
  induction n with
  | zero => simp [paint,scan]
  | succ n ih =>
    change store (paint a f n) n (f n) j = _
    unfold store
    rw [ih]
    split_ifs <;> first | rfl | (congr 1; omega)

variable {I : Type*} {T : I → ℝ}

theorem Fixed.bucket {n : X → ℕ} {key : X × ℕ → ℕ} {take : X × ℕ → Bool}
    (hn : Fixed F n) (hk : Fixed F key) (ht : Fixed F take)
    (a : I → X) (m : Budget T) (l : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => NR53.bucket (fun j => key (a i,j)) (fun j => take (a i,j))
      (n (a i))) T := by
  have j := Fixed.var (F := F) (X := (X × ℕ) × Mem ℕ)
  exact hn.payScan (Fixed.num 0).empty ((j.fst.seq ht).branch
    (j.snd.put (j.fst.seq hk) (j.fst.snd.inc (.num 1))) j.snd) a m l

theorem Fixed.paint {n : X → ℕ} {init : X → Mem Y} {f : X × ℕ → Y}
    (hn : Fixed F n) (ha : Fixed F init) (hf : Fixed F f)
    (a : I → X) (m : Budget T) (l : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => NR53.paint (init (a i)) (fun j => f (a i,j)) (n (a i))) T := by
  have j := Fixed.var (F := F) (X := (X × ℕ) × Mem Y)
  exact hn.payScan ha (j.snd.put j.fst.snd (j.fst.seq hf)) a m l

end NR53
