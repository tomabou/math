import NR15.Tier.Select

/-! P.2 as a paid, all-threshold column selector. Input height and width
are runtime parameters, with no restriction on their relative sizes. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Profile
open NR53 NR53.Elim
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type*} {ε : ℝ} {n w : I → ℕ} {X : I → Grid F}

def time (ε : ℝ) (n w : ℕ) := wideTime (9/4+ε) (min n w) (max n w)

theorem bounds (slack : 0 < ε) {h l : ℕ} (p : 0 < h) (q : 0 < l) :
    ((min h l : ℕ):ℝ) ≤ time ε h l ∧ ((max h l : ℕ):ℝ) ≤ time ε h l ∧
      ((min h l : ℕ):ℝ)*max h l ≤ time ε h l :=
  box_le (lt_min p q) (p.trans_le (le_max_left ..)) le_rfl le_rfl
    (wide_cover (lt_min p q) (by linarith))

theorem select_paid (slack : 0 < ε) (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (X : I → Grid F) :
    Paid F (fun i => ((n i,w i),X i)) (fun i => profile (n i) (w i) (X i))
      (fun i => time ε (n i) (w i)) := by
  let s := (9:ℝ)/4 + ε
  have hs : 2 < s := by unfold s; linarith
  have P := square_product F ε slack
  let a := fun i => ((n i,w i),X i)
  let T := fun i => time ε (n i) (w i)
  have h : Budget T := (Budget.of_nat (fun i => lt_min (hn i) (hw i))).grow
    (fun i => (bounds slack (hn i) (hw i)).1)
  have u := Fixed.var (F := F) (X := Raw F)
  have test := (u.fst.snd.lt u.fst.fst).paid a h
  apply Paid.congr (b := fun i => if decide (w i < n i)
      then eliminate (w i) (w i) (w i) (short (n i) (w i) (X i))
      else eliminate (n i) (w i) (w i) (X i))
  · apply Paid.choose h test
    · let J := {i // decide (w i < n i) = true}
      let f : J → I := Subtype.val
      have le (j : J) : w (f j) ≤ n (f j) := (of_decide_eq_true j.property).le
      have scale (j : J) : T (f j) = wideTime s (w (f j)) (n (f j)) := by
        simp [T,time,s,min_eq_right (le j),max_eq_left (le j)]
      have c : Paid F (a ∘ f) (fun j => short (n (f j)) (w (f j)) (X (f j))) (T ∘ f) :=
        (paid_short P hs (n ∘ f) (w ∘ f) (X ∘ f) (fun j => hw _) le).mono
          (fun j => (scale j).ge)
      have src := Paid.input (F := F) (a := a ∘ f) (T := T ∘ f)
      have k := src.fst.snd
      apply ((k.pair (k.pair k)).pair c).seq
      exact (paid_eliminate P hs (w ∘ f) (w ∘ f) (w ∘ f)
        (fun j => short (n (f j)) (w (f j)) (X (f j))) (fun j => hw _) (fun _ => le_rfl)
        (fun _ => le_rfl)).mono (fun j => by
          change wideTime s (w (f j)) (w (f j)) ≤ T (f j)
          rw [scale]
          apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le j))
          positivity)
    · let J := {i // decide (w i < n i) = false}
      let f : J → I := Subtype.val
      have le (j : J) : n (f j) ≤ w (f j) := le_of_not_gt (of_decide_eq_false j.property)
      have src := Paid.input (F := F) (a := a ∘ f) (T := T ∘ f)
      apply ((src.fst.fst.pair (src.fst.snd.pair src.fst.snd)).pair src.snd).seq
      exact (paid_eliminate P hs (n ∘ f) (w ∘ f) (w ∘ f) (X ∘ f) (fun j => hn _)
        (fun _ => le_rfl) le).mono (fun j => by
          change wideTime s (n (f j)) (w (f j)) ≤ T (f j)
          simp [T,time,s,min_eq_left (le j),max_eq_right (le j)])
  · intro i; simp [profile]

theorem output_paid (slack : 0 < ε) (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (X : I → Grid F) :
    Paid F (fun i => ((n i,w i),X i)) (fun i => output (n i) (w i) (X i))
      (fun i => time ε (n i) (w i)) := by
  let a := fun i => ((n i,w i),X i)
  let T := fun i => time ε (n i) (w i)
  let r := fun i => min (n i) (w i)
  have l (i : I) : (r i:ℝ) ≤ T i := (bounds slack (hn i) (hw i)).1
  have b : Budget T := (Budget.of_nat (fun i => lt_min (hn i) (hw i))).grow l
  have x := Paid.input (F := F) (a := a) (T := T)
  have k := Fixed.var (F := F) (X := Raw F)
  have width : Paid F a r T :=
    ((Fixed.by_test (k.fst.snd.lt k.fst.fst) k.fst.snd k.fst.fst).paid a b).congr
      (fun i => by
        change (if w i < n i then w i else n i) = min (n i) (w i)
        split <;> omega)
  have p := select_paid slack hn hw X
  have s := ((width.pair x.fst.snd).pair p.fst).seq
    (paid_slots F r w (fun i => (profile (n i) (w i) (X i)).1) b l)
  exact width.pair (p.pair s)

end NR15.Tier.Profile
