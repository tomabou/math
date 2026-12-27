import WLMI.ThreadBits.DenseBase

/-! # Full mixed columns and selected columns in the threaded evaluator -/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k : ℕ} {price : ℕ → ℕ}

private theorem mixed {p q a x c : K} (ha : C.g.short b (p*a)) (hc : C.g.short b (p*c))
    (hq : C.g.short j q) (hx : C.g.short j (q*x)) :
    C.g.short (mix C b j) (p*q*(a+x*c)) := by
  rw [mul_add,show p*q*a = p*a*q by ring,show p*q*(x*c) = p*c*(q*x) by ring]
  exact C.g.plus (C.g.times ha hq) (C.g.times hc hx)

theorem formBound {A : Family K (n+m)} (a : Colors n) {x : Flag.Vec K m}
    (ha : Table C.g A b) (hx : Letters C.g x j) :
    Table C.g (Flag.form A a x) (mix C b j) := by
  obtain ⟨p,hp,hp',ep⟩ := ha
  obtain ⟨q,hq,hq',eq⟩ := hx
  refine ⟨p*q,mul_ne_zero hp hq,C.g.mono (Nat.le_succ _) (C.g.times hp' hq'),?_⟩
  intro i z
  obtain ⟨z,rfl⟩ := (slot n m).surjective z
  cases z with
  | inl z =>
    change C.g.short _ (p*q * (Flag.form A a x i (lo m z)))
    rw [Flag.form,Matrix.of_apply,cat_first,mul_right_comm]
    exact C.g.mono (Nat.le_succ _) (C.g.times (ep _ _) hq')
  | inr z =>
    change C.g.short _ (p*q * (Flag.form A a x i (hi n z)))
    rw [Flag.form,Matrix.of_apply,cat_last]
    exact mixed C (ep _ _) (ep _ _) hq' (eq z)

theorem grossBound {A : Family K n} {x : Flag.Vec K n}
    (ha : Table C.g A b) (hx : Letters C.g x j) :
    Table C.g (Flag.gross A x) (mix C b j) := by
  obtain ⟨p,hp,hp',ep⟩ := ha
  obtain ⟨q,hq,hq',eq⟩ := hx
  exact ⟨p*q,mul_ne_zero hp hq,C.g.mono (Nat.le_succ _) (C.g.times hp' hq'),
    fun i k => mixed C (ep i (k,false)) (ep i (k,true)) hq' (eq k)⟩

theorem frame {T : Glass K (n+m) t} (ht : Ready C T price) (A : Family K (n+m))
    (a : Colors n) (x : Flag.Vec K m) (ha : Table C.g A b) (hx : Letters C.g x j) :
    Runs C (charge C price b j) (tree (Flag.frameCode T).program)
      ((axes C n m).repr (A,a,x)) ((family C (n+m)).repr (Flag.frame A a x)) := by
  have h := ht.run (Flag.form A a x) A (formBound C a ha hx)
    (ha.relax (by unfold mix; omega))
  exact (((form C A a x hx).mono (le_max_left ..)).pair
    (Runs.plain rfl (C.out_fst _))).seq (h.mono (le_max_right ..))

theorem quotient {T : Glass K (n+m) t} (ht : Ready C T price) (A : Family K (n+m))
    (x : Flag.Vec K (n+m)) (ha : Table C.g A b) (hx : Letters C.g x j) :
    Runs C (charge C price b j) (tree (Flag.quotientCode (n:=n) (m:=m) T).program)
      (.prod ((family C (n+m)).repr A) (Start.field C x))
      ((family C n).repr (Flag.quotient (n:=n) (m:=m) A x)) := by
  have h := ht.run (Flag.gross A x) A (grossBound C ha hx) (ha.relax (by unfold mix; omega))
  have u := (((gross C A x hx).mono (le_max_left j (price (mix C b j)))).pair
    (Runs.plain rfl (C.out_fst _))).seq (h.mono (le_max_right ..))
  exact u.seq ⟨C.free rfl,C.repr (p:=Flag.cropCode (n:=n) (m:=m))
    (Twin.Proofs.WLMI.Flag.cropCode C.link) (Flag.normalize (Flag.gross A x,A))⟩

theorem chart {T : Glass K n t} (ht : Ready C T price) (A : Family K n) (a : Colors n)
    (ha : Table C.g A b) :
    Runs C (price b) (tree (Flag.chartCode T).program)
      (.prod ((family C n).repr A) ((colors n).repr a))
      ((family C n).repr (Flag.chart A (pick a))) := by
  have h := ht.run _ A (ha.select (pick a)) ha
  apply Runs.seq (y:=.prod (C.matrix (Flag.cols A (pick a))) ((family C n).repr A))
  · apply Runs.pair
    · exact ⟨C.free rfl,C.repr (p:=Flag.composeCols)
        (Twin.Proofs.WLMI.Flag.composeCols C.link) (A,a)⟩
    · exact ⟨C.free rfl,C.out_fst _⟩
  · exact h

end WLMI.ThreadBits.Dense
