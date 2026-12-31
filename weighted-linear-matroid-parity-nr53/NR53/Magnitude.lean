import NR53.Digits
import NR53.Budget

/-! No input promise on W is used for control. The program scans the
weight array and obtains the largest absolute value as a signed integer. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def magnitude (w : Mem ℤ) : ℕ → ℕ :=
  scan 0 (fun j k => max k (w j).natAbs)

theorem magnitude_le {w : Mem ℤ} {W p : ℕ} :
    magnitude w p ≤ W ↔ ∀ j < p, (w j).natAbs ≤ W := by
  induction p with
  | zero => simp [magnitude,scan]
  | succ p ih =>
    change max (magnitude w p) (w p).natAbs ≤ W ↔ _
    rw [max_le_iff,ih]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact a j h
      · exact b
    · exact fun a => ⟨fun j hj => a j (by omega),a p (by omega)⟩

def high (x : Input F) := magnitude x.2.2 x.pairs

omit [Field F] [DecidableEq F] in
theorem high_le {x : Input F} {W : ℕ} : high x ≤ W ↔ x.bounded W := by
  rw [high,magnitude_le]
  exact ⟨fun h j => h _ j.isLt,fun h j hj => h ⟨j,hj⟩⟩

omit [Field F] [DecidableEq F] in
theorem bounded_high (x : Input F) : x.bounded (high x) := high_le.mp le_rfl

theorem Fixed.absInt {X : Type} {w : X → ℤ} (h : Fixed F w) :
    Fixed F (fun x => ((w x).natAbs:ℤ)) := by
  apply (Fixed.by_test ((Fixed.int 0).le h) h ((Fixed.int 0).minus h)).congr
  intro x
  split <;> omega

theorem Fixed.maxInt {X : Type} {f g : X → ℤ} (h : Fixed F f) (k : Fixed F g) :
    Fixed F (fun x => max (f x) (g x)) :=
  (Fixed.by_test (h.le k) k h).congr (by intro x; split <;> omega)

theorem paid_high (x : I → Input F) {T : I → ℝ} (h : Budget T)
    (hp : ∀ i, ((x i).pairs:ℝ) ≤ T i) :
    Paid F x (fun i => (high (x i):ℤ)) T := by
  let a := fun i k => (magnitude (x i).2.2 k : ℤ)
  have src := Paid.input (F := F) (a := x) (T := T)
  apply Paid.loop (s := a) h (U := fun _ => 1) (fun _ => le_rfl) 1
    (n := fun i => (x i).pairs) (by simpa using hp) src.fst.snd
  · exact (Fixed.int 0).paid x h
  · have u := Fixed.var (F := F) (X := (Input F × ℕ) × ℤ)
    have body := u.snd.maxInt ((u.fst.fst.snd.snd.get u.fst.snd).absInt)
    apply Paid.congr (body.paid _ (fun _ => le_rfl))
    intro j
    simp only [a,magnitude,scan,Nat.cast_max]

def logLoop (F : Type) : Code F ℤ ℕ :=
  .seq (.pair .id (.num 0)) (.halveLoop (.seq (.pair .snd (.num 1)) .inc))

theorem logLoop_spec (F : Type) [Field F] [DecidableEq F] (n : ℕ) :
    (logLoop F).run (n:ℤ) = (Nat.log 2 n,6*Nat.log 2 n+4) := by
  let body : ℤ × ℕ → ℕ × ℕ := fun x => (x.2+1,2)
  have aux (k m : ℕ) : halvings body (k:ℤ) m =
      (m+Nat.log 2 k,6*Nat.log 2 k+3) := by
    induction k using Nat.strong_induction_on generalizing m with
    | h k ih =>
      rw [halvings]
      by_cases hk : 2 ≤ k
      · have h' : (2:ℤ) ≤ k := by exact_mod_cast hk
        rw [ite_eq_left h']
        change ((halvings body ((k:ℤ)/2) (m+1)).1,
          4+2+(halvings body ((k:ℤ)/2) (m+1)).2) = _
        have le : k/2 < k := by omega
        rw [show (k:ℤ)/2 = (↑(k/2:ℕ):ℤ) by omega,ih _ le,
          Nat.log_of_one_lt_of_le (by decide) hk]
        simp only [Prod.mk.injEq]
        omega
      · rw [ite_eq_right (by omega : ¬ (2:ℤ) ≤ k),Nat.log_of_lt (by omega : k < 2)]
        simp
  change ((halvings body (n:ℤ) 0).1,1+(halvings body (n:ℤ) 0).2) = _
  rw [aux]
  simp only [Prod.mk.injEq]
  omega

theorem paid_log (F : Type) [Field F] [DecidableEq F] (n : I → ℕ)
    {T : I → ℝ} (ht : Budget T) (le : ∀ i, (logFactor (n i) : ℝ) ≤ T i) :
    Paid F (fun i => (n i:ℤ)) (fun i => logFactor (n i)) T := by
  have add := (Fixed.var.plus (Fixed.int 2)).paid (F := F) (fun i => (n i:ℤ)) ht
  apply add.seq
  refine ⟨logLoop F,10,fun i => ?_⟩
  dsimp only
  rw [show (n i:ℤ)+2 = ((n i+2:ℕ):ℤ) by omega,logLoop_spec]
  refine ⟨rfl,?_⟩
  push_cast
  change 6 * (logFactor (n i):ℝ) + 4 ≤ 10 * T i
  linarith [le i,ht i]

end NR53
