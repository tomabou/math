import NR15.Flag.Glass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

theorem paySearch {X Y : Type} {a : ι → X} {f : X × ℕ → ℕ}
    {p : (X × ℕ) × ℕ → Bool} {count : X → ℕ} {b : X → Y} {read : (X × ℕ) × ℕ → Y}
    (c : Fixed F count) (e : Fixed F b) (r : Fixed F f)
    (z : Fixed F p) (g : Fixed F read) (t : Budget T)
    (u : Budget U) (d : ∀ i, (count (a i):ℝ)*U i ≤ T i)
    (l : ∀ i, ∀ j < count (a i), (logFactor (f (a i,j)):ℝ) ≤ U i) :
    Paid F a (fun i => tab (b (a i)) (count (a i)) fun j =>
      read ((a i,j),Bisect.boundary (fun k => p ((a i,j),k)) (f (a i,j)))) T := by
  let n := count ∘ a
  apply Paid.tabulate t u 1 (fun i => by simpa using d i) (c.paid _ t) (e.paid _ t)
  let w := fun x : Tick n => (a x.1,x.2.val)
  have v : Budget (fun x : Tick n => U x.1) := fun _ => u _
  have q := Bisect.paid (a:=w) (f:=fun j k => p (w j,k)) (T:=fun _ => 1)
    (fun _ => le_rfl) r (z.paid _ (fun _ => le_rfl))
  exact (Paid.input.pair (q.mono (fun x => by rw [mul_one];exact l _ _ x.2.isLt))).thenFixed g v

theorem price_mono (e : n ≤ m) : Merge.price n ≤ Merge.price m :=
  mul_le_mul (Nat.cast_le.mpr (by omega)) (add_le_add_left
    (Nat.cast_le.mpr (logFactor_mono e)) _) (by positivity) (by positivity)

theorem price_buy (v : a ≤ n+2) (e : b ≤ n) :
    (a:ℝ)*logFactor b ≤ Merge.price n :=
  mul_le_mul (Nat.cast_le.mpr v)
    ((Nat.cast_le.mpr (logFactor_mono e)).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity) (by positivity)

abbrev Plan (F : Type) := (ℕ × Mem ℤ) × ℕ × Mem F

theorem paid_expose (a : ι → Plan F)
    (h : ∀ i, Merge.price ((a i).1.1+(a i).2.1) ≤ T i) :
    Paid F a (fun i => expose (a i).1.1 (a i).2.1 (a i).2.2 (a i).1.2) T := by
  have v : Budget T := fun i => (Merge.floor _).trans (h i)
  have u : ∀ i, Merge.price (a i).1.1 ≤ T i :=
    fun i => (price_mono (Nat.le_add_right _ _)).trans (h i)
  have p := (Paid.input (F:=F) (a:=a) (T:=T)).pair
    (Paid.input.fst.seq (Merge.paid_sort.mono u))
  let X := Plan F × Mem ℕ
  have z := p.seq (Fixed.payScan
    (show Fixed F (fun x : X => x.1.1.1) by circuit)
    (show Fixed F (fun x : X => (fun _ : ℕ => x.1.2.2)) by circuit)
    (show Fixed F (fun x : (X × ℕ) × Rows F => wipe x.1.1.2 x.1.2 x.2) by circuit)
    _ v (fun i => (Merge.base _).trans (u i)))
  let Y := X × Rows F
  refine (p.pair z).seq (paySearch
    (show Fixed F (fun x : Y => x.1.1.2.1+1) by circuit)
    (show Fixed F (fun x : Y => x.1.1.2.2) by circuit)
    (show Fixed F (fun x : Y × ℕ => x.1.1.1.1.1) by circuit)
    (show Fixed F (fun x : (Y × ℕ) × ℕ =>
      hit x.1.1.1.1.1.1 x.1.1.1.1.1.2 x.1.1.1.2 x.1.2 x.2) by
      let j := Fixed.var (F:=F) (X:=(Y × ℕ) × ℕ)
      exact (j.snd.lt j.fst.fst.fst.fst.fst.fst).branch
        (j.fst.snd.asInt.le (j.fst.fst.fst.fst.fst.snd.get (j.fst.fst.fst.snd.get j.snd))) (.bit true))
    (show Fixed F (fun x : (Y × ℕ) × ℕ => x.1.1.2 x.2) by circuit)
    v (U:=fun i => (logFactor (a i).1.1:ℝ))
    (fun i => Nat.one_le_cast.mpr (logFactor_pos _)) ?_ (fun _ _ _ => le_rfl))
  intro i
  exact (price_buy (n:=(a i).1.1+(a i).2.1) (a:=(a i).2.1+1) (by omega)
    (Nat.le_add_right _ _)).trans (h i)

end NR15.Flag.Glass
