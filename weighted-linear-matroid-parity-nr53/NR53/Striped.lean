import NR53.Preimages

/-! Write one scalar entry in one of several tables for each axis. Each table starts with its own existing array handle. The whole pass takes linear time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

def striped (f : ℕ → ℕ) (base : Mem (Mem Y)) (put : ℕ → Y) : ℕ → Mem (Mem Y) :=
  scan base fun i a => store a (f i) (store (a (f i)) i (put i))

theorem stripe_at (f : ℕ → ℕ) (base : Mem (Mem Y)) (put : ℕ → Y) (n j i : ℕ) :
    striped f base put n j i = if i < n ∧ f i = j then put i else base j i := by
  induction n with
  | zero => simp [striped,scan]
  | succ n ih =>
    change store (striped f base put n) (f n) (store (striped f base put n (f n)) n (put n)) j i = _
    by_cases t : i = n
    · subst i
      by_cases l : f n = j
      · subst j; simp [store]
      rw [store_other _ _ (Ne.symm l),ih];simp [l]
    by_cases l : j = f n
    · subst j
      rw [store_same,store_other _ _ t,ih];simp only [show i < n+1 ↔ i < n by omega]
    rw [store_other _ _ l,ih];simp only [show i < n+1 ↔ i < n by omega]

theorem stripes_paid {n : X → ℕ} {f : X × ℕ → ℕ} {a : X → Mem (Mem Y)} {v : X × ℕ → Y}
    (s : Fixed F n) (w : Fixed F f) (h : Fixed F a) (g : Fixed F v) 
    (x : I → X) (u : Budget T) (l : ∀ i, (n (x i):ℝ) ≤ T i) :
    Paid F x (fun i => striped (fun j => f (x i,j)) (a (x i)) (fun j => v (x i,j)) (n (x i))) T := by
  have y := Fixed.var (F:=F) (X:=(X × ℕ) × Mem (Mem Y))
  have b := y.fst.seq w
  exact s.payScan h (y.snd.put b ((y.snd.get b).put y.fst.snd (y.fst.seq g))) x u l

end NR53.Packing
