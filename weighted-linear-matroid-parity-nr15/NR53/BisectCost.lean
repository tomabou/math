import NR53.Bisect
import NR53.FixedLogic

/-! Uniform bisection. The test is evaluated on the actual current
midpoint, using the very same code at each iteration. -/
set_option autoImplicit false
namespace NR53.Bisect
variable {I : Type*} {X F : Type} [Field F] [DecidableEq F]
  {T : I → ℝ} {a : I → X} {n : X → ℕ} {f : I → ℕ → Bool}

theorem paid {a : I → X} (h : Budget T) (v : Fixed F n)
    (t : Paid F (fun i : I × ℕ => (a i.1,i.2))
      (fun i => f i.1 i.2) (fun i => T i.1)) :
    Paid F a (fun i => boundary (f i) (n (a i)))
      (fun i => (logFactor (n (a i)):ℝ)*T i) := by
  let N := fun i => n (a i)
  let Z := fun i => depth (N i)
  let s := fun i => trace (f i) (N i)
  let G := fun i => (logFactor (N i):ℝ)*T i
  have l : Budget (fun i => (logFactor (N i):ℝ)) :=
    Budget.of_nat (fun i => logFactor_pos _)
  have b : Budget G := l.mul h
  have y := (v.asInt.paid a b).seq (paid_log F N b
    (fun i => le_mul_of_one_le_right (l.nonneg i) (h i)))
  have count := y.thenFixed (Fixed.var.inc (.num 1)) b
  suffices Paid F a (fun i => s i (Z i)) G from this.snd
  apply Paid.loop (s := s) (n := Z) b h 2 _ count
  · exact ((Fixed.num 0).pair v).paid a b
  · have q := Fixed.var (F := F) (X := (X × ℕ) × ℕ × ℕ)
    have m := (q.snd.fst.inc q.snd.snd).quot (.num 2)
    have w := t.pull (fun j : Tick Z => (j.1,mid (s j.1 j.2.val)))
    have u := Fixed.var (F := F) (X := (ℕ × ℕ) × Bool)
    have e := (u.fst.fst.inc u.fst.snd).quot (.num 2)
    let x := fun j : Tick Z => ((a j.1,j.2.val),s j.1 j.2.val)
    have c := h.pull (fun j : Tick Z => j.1)
    have test := ((q.fst.fst.pair m).paid x c).seq w
    exact ((q.snd.paid x c).pair test).thenFixed
      (u.snd.branch (u.fst.fst.pair e) ((e.inc (.num 1)).pair u.fst.snd)) c
  · intro i
    have z : Z i ≤ 2*logFactor (N i) := by
      unfold Z depth; have := logFactor_pos (N i); omega
    unfold G
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) (h.nonneg _)

end NR53.Bisect
