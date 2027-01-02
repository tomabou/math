import NR53.ScanIds

/-! Group indices by a natural-valued key. All buckets are built by a single forward scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53

variable {F X : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

def preimages (f : ℕ → ℕ) :=
  scan (fun _ => (0,fun _ => 0) : Mem Ids)
    (fun i a => store a (f i) (pushId i (a (f i))))

theorem preimages_eq (f : ℕ → ℕ) (n j : ℕ) :
    preimages f n j = enumerate (fun i => decide (f i = j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (preimages f n) (f n) (pushId n (preimages f n (f n))) j =
      (if decide (f n = j) then pushId n (enumerate _ n) else enumerate _ n)
    by_cases e : f n = j
    · subst j
      simp only [store_same,ih,decide_true,ite_true]
    · rw [store_other _ _ (Ne.symm e),ite_eq_right (by simpa using e),ih]

theorem preimages_spec (f : ℕ → ℕ) (n j : ℕ) :
    Lists (fun i => decide (f i = j)) n (preimages f n j) := by
  rw [preimages_eq]
  exact enumerate_spec _ _

theorem Fixed.pushId {x : X → ℕ} {a : X → Ids}
    (v : Fixed F x) (u : Fixed F a) :
    Fixed F (fun i => NR53.pushId (x i) (a i)) :=
  (u.fst.inc (.num 1)).pair (u.snd.put u.fst v)

theorem Fixed.preimages {n : X → ℕ} {f : X × ℕ → ℕ}
    (h : Fixed F n) (v : Fixed F f) (a : I → X)
    (b : Budget T) (l : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => NR53.preimages (fun j => f (a i,j)) (n (a i))) T := by
  have w := Fixed.var (F := F) (X := (X × ℕ) × Mem Ids)
  have g := w.fst.seq v
  exact h.payScan ((Fixed.num 0).pair (Fixed.num 0).empty).empty
    (w.snd.put g (w.fst.snd.pushId (w.snd.get g))) a b l

end NR53
