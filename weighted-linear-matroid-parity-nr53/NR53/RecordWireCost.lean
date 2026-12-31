import NR53.WirePaid

/-! Sparse solutions of affine two-variable systems. Reading out a variable twice overwrites it with the same solved value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Wires
open NR53.Union
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {s : X → Net F} {c : X → Eqn F}
variable {a : I → X} {h : I → Net F} {r : I → Eqn F} {l j : I → ℕ}
variable {b : I → SetUp F} {n : I → ℕ}
variable (u : Budget T) (g : Budget (fun i => (l i:ℝ)))

section

def Seen (b : SetUp F) (k p : ℕ) : Prop :=
  ∃ i < k, p = (b.2 i).1.1 ∨ p = (b.2 i).2.1.1

def dump (b : SetUp F) (f : Mem F) : ℕ → Mem F
  | 0 => fun _ => 0
  | k+1 =>
    let e := b.2 k
    store (store (dump b f k) e.1.1 (f e.1.1)) e.2.1.1 (f e.2.1.1)

def small (n : ℕ) (b : SetUp F) :=
  let l := logFactor n
  let h := network b.2 l b.1
  dump b (expand h l (assigned b.2 l h b.1)) b.1

def sparse (n : ℕ) (b : SetUp F) := (met b (small n b),small n b)

variable {e : SetUp F} {f : Mem F} {p m k : ℕ}

theorem dump_seen (a : Seen e k p) : dump e f k p = f p := by
  induction k with
  | zero => obtain ⟨i,c,_⟩ := a; omega
  | succ k ih =>
    rw [dump]
    simp only [store]
    split_ifs with x y
    · rw [x]
    · rw [y]
    · obtain ⟨i,h,l⟩ := a
      have c : i ≠ k := by rintro rfl; tauto
      exact ih ⟨i,by omega,l⟩

theorem dump_other (a : ¬ Seen e k p) : dump e f k p = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have z : p ≠ (e.2 k).2.1.1 := fun h => a ⟨k,Nat.lt_succ_self _,.inr h⟩
    have y : p ≠ (e.2 k).1.1 := fun h => a ⟨k,Nat.lt_succ_self _,.inl h⟩
    simp only [dump,store,ite_eq_right z,ite_eq_right y]
    exact ih fun ⟨i,h,l⟩ => a ⟨i,Nat.lt_succ_of_lt h,l⟩

theorem sparse_same (h : Bounded m e) (a : Seen e e.1 p) :
    (sparse m e).2 p = solve m e p := by
  obtain ⟨i,g,b⟩ := a
  have u : p < m := b.elim (fun z => z.trans_lt (h _ g).1) (fun z => z.trans_lt (h _ g).2)
  simp only [sparse,small,solve,readout,dump_seen (k:=e.1) (e:=e) (p:=p) ⟨i,g,b⟩,tab_in _ _ u]

theorem sparse_zero (m : ℕ) (a : ¬ Seen e e.1 p) : (sparse m e).2 p = 0 := dump_other a

theorem sparse_ok (q : Bounded m e) :
    (sparse m e).1 = true ↔ ∃ f, Fits e f := by
  refine (met_iff _ _).trans ⟨fun z => ⟨_,z⟩,?_⟩
  rintro ⟨f,h⟩ i l
  change Holds (sparse m e).2 _
  rw [Holds,sparse_same q (p:=(e.2 i).1.1) ⟨i,l,.inl rfl⟩,
    sparse_same q (p:=(e.2 i).2.1.1) ⟨i,l,.inr rfl⟩]
  exact solves q h i l

end

/-! Solve only at the indices occurring in the equations. The ambient size contributes a logarithm. -/
section

include u in
theorem paid_unwind {x : I → Mem F}
    (w : Paid F a l T) (d : Paid F a h T) (v : Paid F a x T)
    (i : Paid F a j T) (p : ∀ i, (l i:ℝ) ≤ T i) :
    Paid F a (fun i => expand (h i) (l i) (x i) (j i)) T := by
  have q := paid_path d i w u p
  have z := Fixed.var (F:=F) (X:=Aff F × Mem F)
  exact (q.pair v).thenFixed
    ((z.fst.snd.fst.mul (z.snd.get z.fst.fst)).add z.fst.snd.snd) u

include u g in
theorem paid_dump {x : I → Mem F} (c : Paid F a b T) (w : Paid F a l T) (d : Paid F a h T)
    (v : Paid F a x T) (p : ∀ i, ((b i).1:ℝ)*l i ≤ T i) :
    Paid F a (fun i => dump (b i) (expand (h i) (l i) (x i)) (b i).1) T := by
  apply (c.pair (w.pair (d.pair v))).seq
  apply Paid.loop (s:=fun i => dump (b i) (expand (h i) (l i) (x i))) u g 1
    (by simpa using p) Paid.input.fst.fst ((Fixed.lit 0).empty.paid _ u)
  let z := Fixed.var (F:=F) (X:=((SetUp F × ℕ × Net F × Mem F) × ℕ) × Mem F)
  let y := fun j : Tick (fun i => (b i).1) =>
    (((b j.1,l j.1,h j.1,x j.1),j.2.val),dump (b j.1)
      (expand (h j.1) (l j.1) (x j.1)) j.2.val)
  have t : Budget (fun j : Tick (fun i => (b i).1) => (l j.1:ℝ)) := fun j => g _
  have s := (z.fst.fst.fst.snd.get z.fst.snd).paid y t
  have r := Paid.input (F:=F) (a:=y) (T:=fun j => (l j.1:ℝ))
  have b₀ := r.fst.fst.snd
  have m := paid_unwind t b₀.fst b₀.snd.fst b₀.snd.snd s.fst.fst (fun _ => le_rfl)
  have n := paid_unwind t b₀.fst b₀.snd.fst b₀.snd.snd s.snd.fst.fst (fun _ => le_rfl)
  have k := Fixed.var (F:=F) (X:=Mem F × Eqn F × F × F)
  have e := k.snd.fst
  exact (r.snd.pair (s.pair (m.pair n))).thenFixed
    ((k.fst.put e.fst.fst k.snd.snd.fst).put e.snd.fst.fst k.snd.snd.snd) t

def smallTime (n k : ℕ) := (k+1)*logFactor n

include u
theorem paid_sparse (v : Paid F a b T) (c : Paid F a n T)
    (w : ∀ i, (smallTime (n i) (b i).1:ℝ) ≤ T i) :
    Paid F a (fun i => sparse (n i) (b i)) T := by
  have z : Budget (fun i => (logFactor (n i):ℝ)) :=
    fun i => Nat.one_le_cast.mpr (logFactor_pos _)
  have h (i) : (logFactor (n i):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (w i)
  have k (i) : ((b i).1:ℝ)*logFactor (n i) ≤ T i := by
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr (Nat.mul_le_mul_right _
      (Nat.le_succ (b i).1))).trans (w i)
  have l := (c.thenFixed Fixed.var.asInt u).seq (paid_log F n u h)
  have s := paid_network u z v l k
  have d := paid_assign u z v l s k
  have q := paid_dump u z v l s d k
  exact ((v.pair q).seq (paid_met u _ (fun i =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (z i)).trans (k i)))).pair q

end

end NR53.Wires
