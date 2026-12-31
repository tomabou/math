import Rank2.Fast.Probe

/-! Repeated membership queries. Each label is an ordinary address of
the input vector. All equality tests refer to a single scalar or index. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Label
variable {x : Fin n → K} {a : Fin n → ℕ} {s : Support n}
open Code

abbrev Tags (n : ℕ) := Table (Fin n) Index
abbrev Working (d n : ℕ) := Both (SeriesIn d n) (Tags n)
abbrev Advance (d n : ℕ) := Code (Working d n) (Working d n)

def chooseEntry (t d : ℕ) (j : Fin n) : Code (Working d n) Flag :=
  let x := Code.number (A := Working d n) (High t j)
  let a := atIdx (Code.snd (A := SeriesIn d n) (B := Tags n)) j
  let y := plus (plus a a) (number 1)
  .cond (.le x y) (.le y x) (.flag false)

def revise (d : ℕ) (i : Fin n) : Code (Both (Working d n) (Mask n)) Index :=
  .plus (.plus (atIdx (.seq .fst .snd) i) (atIdx (.seq .fst .snd) i))
    (.cond (atIdx .snd i) (.number 1) (.number 0))

def update (p : Probe d n) (t : ℕ) : Advance d n :=
  ((.pair .fst (.tab (chooseEntry t d)) : Code (Working d n) _).seq p).keep
    (.pair (.seq .fst .fst) (.tab (revise d)))

variable [DecidableEq K] {z : Fin d → K} {p : Probe d n}

theorem choose_ok (g : Gauge K) (z : Fin d → K) (x : Fin n → K) (a : Fin n → ℕ)
    (t : ℕ) (j : Fin n) :
    Meets ((chooseEntry t d j).run (height g) ((z,x),a)) (candidates t a j) 19 0 := by
  by_cases he : High t j = a j + a j + 1
  · simp [chooseEntry,Meets,atIdx,Code.run,Run.step,Run.bind,Run.pure,candidates,he]
  by_cases hi : High t j ≤ a j + a j + 1
  · have hl : ¬ a j + a j + 1 ≤ High t j := by omega
    simp [chooseEntry,Meets,atIdx,Code.run,Run.step,Run.bind,Run.pure,candidates,he,hi,hl]
  · simp [chooseEntry,Meets,atIdx,Code.run,Run.step,Run.bind,Run.pure,candidates,he,hi]

theorem revise_ok (g : Gauge K) (z : Fin d → K) (x : Fin n → K) (a : Fin n → ℕ)
    (s : Support n) (i : Fin n) :
    Meets ((revise d i).run (height g) (((z,x),a),s)) (refineBy a s i) 10 0 := by
  cases hs : s i <;>
    simp [revise,refineBy,Meets,atIdx,Code.run,Run.step,Run.bind,Run.pure,hs]

theorem update_ok (hp : Checks p w P) (hz : Stage.Alphabet g b z)
    (hx : Stage.Bounded g h x) (ha : Good (t+1) x a) :
    ∃ a', Meets ((update p t).run (height g) ((z,x),a)) ((z,x),a')
      (n*33+w) (P.eval (b+n+h)) ∧ Good t x a' := by
  obtain ⟨r,hr,he⟩ := hp K g b h z x (candidates t a) hz hx
  have h₀ : Meets ((Code.fst : Code (Working d n) _).run (height g) ((z,x),a)) (z,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.seq .fst .fst : Code (Both (Working d n) (Mask n)) _).run
      (height g) (((z,x),a),r)) (z,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := Code.tab_meets (choose_ok g z x a t)
  have h₃ := Code.tab_meets (revise_ok g z x a r)
  rw [Fintype.card_fin] at h₂ h₃
  exact ⟨_,(keep_meets (seq_meets (pair_meets h₀ h₂) hr)
    (pair_meets h₁ h₃)).weaken (by omega) (by omega),chosen ha he⟩

def repeatBits (p : Probe d n) : ℕ → Advance d n
  | 0 => .arg
  | t+1 => (update p t).seq (repeatBits p t)

theorem repeat_ok (hp : Checks p w P) (hz : Stage.Alphabet g b z)
    (hx : Stage.Bounded g h x) (ha : Good t x a) :
    ∃ a', Meets ((repeatBits p t).run (height g) ((z,x),a)) ((z,x),a')
      (t*(n*33+w)) (P.eval (b+n+h)) ∧ Good 0 x a' := by
  induction t generalizing a with
  | zero => exact ⟨a,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,ha⟩
  | succ t ih =>
    obtain ⟨u,hu,hu'⟩ := update_ok hp hz hx ha
    obtain ⟨v,hv,hv'⟩ := ih hu'
    rw [Nat.succ_mul,add_comm (t*_)]
    exact ⟨_,(seq_meets hu hv).weaken le_rfl (by omega),hv'⟩

end Label
end Rank2.Fast

