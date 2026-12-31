import NR53.ReserveCost
import NR53.Buckets
import NR53.BundleKeyLists

/-! Select a priority maximum independently for each key by scanning individual records. A score of zero denotes absence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.ByKey
open Finset Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j l k : ℕ} {x : I → X} {N : X → ℕ} {a b f : ℕ → ℕ} {p : ℕ → Bool}
  {A B G : X × ℕ → ℕ} {P : X × ℕ → Bool}

abbrev Map := Mem ℕ × Mem ℕ

def put (k s v : ℕ) (y : Map) : Map :=
  if y.1 k < s+1 then (store y.1 k (s+1),store y.2 k v) else y

def collect (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ) :=
  scan ((fun _ => 0),(fun _ => 0)) (fun i y => if p i then put (a i) (b i) (f i) y else y)

def winners (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ) (n : ℕ) := (collect a p b f n).2

theorem at_key (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ) (n k : ℕ) :
    let y := collect a p b f
    (y (n+1)).1 k = (if p n = true ∧ a n = k then max ((y n).1 k) (b n+1) else (y n).1 k) ∧
    (y (n+1)).2 k =
      (if p n = true ∧ a n = k ∧ (y n).1 k < b n+1 then f n else (y n).2 k) := by
  dsimp only
  change (if p n then put (a n) (b n) (f n) (collect a p b f n) else collect a p b f n).1 k = _ ∧
    (if p n then put (a n) (b n) (f n) (collect a p b f n) else collect a p b f n).2 k = _
  by_cases t : p n = true
  case neg => simp [t]
  by_cases h : a n = k
  · by_cases v : (collect a p b f n).1 k < b n+1
    · simp [t,put,h,v,max_eq_right v.le,store]
    simp [t,put,h,v,max_eq_left (not_lt.mp v)]
  by_cases u : (collect a p b f n).1 (a n) < b n+1
  · simp [t,put,u,h,store,Ne.symm h]
  simp [t,put,u,h]

/-! An output cell is either empty or the image of an actual input record of maximal priority. -/
theorem collected (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ) (n k : ℕ) :
    let y := collect a p b f n
    (∀ i < n, p i = true → a i = k → b i + 1 ≤ y.1 k) ∧
    ((y.1 k = 0 ∧ y.2 k = 0) ∨
      ∃ j < n, p j = true ∧ a j = k ∧ y.1 k = b j + 1 ∧ y.2 k = f j) := by
  induction n with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,.inl ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨w,v⟩ := at_key a p b f n k
    dsimp only at ih ⊢
    constructor
    · intro i l r u
      rw [w]
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|h
      · rw [ite_eq_left ⟨r,u⟩];exact le_max_right ..
      exact (ih.1 i h r u).trans (by split <;> first | exact le_max_left .. | exact le_rfl)
    by_cases h : p n = true ∧ a n = k ∧ (collect a p b f n).1 k < b n+1
    · rw [w,v,ite_eq_left h,ite_eq_left ⟨h.1,h.2.1⟩,max_eq_right h.2.2.le]
      exact .inr ⟨n,lt_add_one _,h.1,h.2.1,rfl,rfl⟩
    have eq : (collect a p b f (n+1)).1 k = (collect a p b f n).1 k := by
      rw [w]
      split
      · rename_i u
        exact max_eq_left (not_lt.mp (fun e => h ⟨u.1,u.2,e⟩))
      rfl
    rw [eq,v,ite_eq_right h]
    rcases ih.2 with u|⟨j,l,x⟩
    · exact .inl u
    exact .inr ⟨j,Nat.lt_succ_of_lt l,x⟩

theorem winner (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ) (n k : ℕ) :
    (winners a p b f n k = 0 ∧ ∀ i < n, p i = true → a i ≠ k) ∨
    ∃ j < n, p j = true ∧ a j = k ∧ winners a p b f n k = f j ∧
      ∀ i < n, p i = true → a i = k → b i ≤ b j := by
  obtain ⟨m,h⟩ := collected a p b f n k
  rcases h with ⟨u,v⟩|⟨j,l,y,z,s,e⟩
  · exact .inl ⟨v,fun i h q r => by have := m i h q r;omega⟩
  exact .inr ⟨j,l,y,z,e,fun i h q r => by have := m i h q r;omega⟩

/-! The keyed maxima of all groups together take linear time in the input length. -/
theorem winner_for (a : ℕ → ℕ) (p : ℕ → Bool) (b f : ℕ → ℕ)
    (i : Fin n) (h : p i.val = true) :
    ∃ j : Fin n, p j.val = true ∧ a j.val = a i.val ∧
      winners a p b f n (a i.val) = f j.val ∧
      ∀ k : Fin n, p k.val = true → a k.val = a i.val → b k.val ≤ b j.val := by
  rcases winner a p b f n (a i.val) with ⟨_,m⟩|⟨j,l,d,r,t,k⟩
  · exact (m i.val i.isLt h rfl).elim
  exact ⟨⟨j,l⟩,d,r,t,fun v => k _ v.isLt⟩

theorem paid_winners (hn : Fixed F N) (ha : Fixed F A) (hp : Fixed F P)
    (hb : Fixed F B) (hf : Fixed F G) (x : I → X) (h : Budget T) (l : ∀ i, (N (x i):ℝ) ≤ T i) :
    Paid F x (fun i => winners (fun j => A (x i,j)) (fun j => P (x i,j))
      (fun j => B (x i,j)) (fun j => G (x i,j)) (N (x i))) T := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Map)
  have w := v.fst.seq ha
  have u := (v.fst.seq hb).inc (Fixed.num 1)
  have d := (v.snd.fst.put w u).pair (v.snd.snd.put w (v.fst.seq hf))
  have z := (Fixed.num (F:=F) (X:=X) 0).empty
  exact (hn.payScan (z.pair z) ((v.fst.seq hp).branch
    (Fixed.by_test ((v.snd.fst.get w).lt u) d v.snd) v.snd) x h l).snd

end NR53.Reserve.ByKey
