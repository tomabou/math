import NR15.Root.HighCost

/-! Gather into an array using the physical identifiers themselves
as addresses. No initialization dependent on the identifier range
is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Stack
open NR53 NR15.Run Finset RangeCheck
variable {F I X Y : Type} [Field F] [DecidableEq F]
  {x : Stack} {m : Mem Y} {f : ℕ → Y} {n i : ℕ}

def fill (x : Stack) (m : Mem Y) (f : ℕ → Y) (n : ℕ) :=
  scan m (fun j d => store d (x.2 j) (f (x.2 j))) n
def spread (x : Stack) (m : Mem Y) (f : ℕ → Y) := fill x m f x.1

theorem fill_get : fill x m f n i = if i ∈ (range n).image x.2 then f i else m i := by
  induction n with
  | zero => simp [fill,scan]
  | succ n ih =>
    rw [show fill x m f (n+1) = store (fill x m f n) (x.2 n) (f (x.2 n)) from rfl]
    by_cases h : i = x.2 n
    · simp [h,range_add_one]
    simp [store_other _ _ h,ih,h,range_add_one]

theorem spread_on (p : i ∈ support x) : spread x m f i = f i :=
  fill_get.trans (ite_eq_left p)

theorem spread_off (p : i ∉ support x) : spread x m f i = m i :=
  fill_get.trans (ite_eq_right p)

theorem pay_spread {ι : Type*} {T : ι → ℝ} {a : ι → X}
    {g : X × ℕ → Y} {l : X → Stack} {b : X → Mem Y}
    (p : Fixed F g) (q : Fixed F l) (u : Fixed F b)
    (t : Budget T) (w : ∀ i, ((l (a i)).1:ℝ) ≤ T i) :
    Paid F a (fun i => spread (l (a i)) (b (a i)) (fun j => g (a i,j))) T := by
  let f := fun z : (X × ℕ) × Mem Y => store z.2 ((l z.1.1).2 z.1.2)
    (g (z.1.1,(l z.1.1).2 z.1.2))
  have h := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have j := (h.fst.fst.seq q).snd.get h.fst.snd
  have e : Fixed F f := h.snd.put j ((h.fst.fst.pair j).seq p)
  exact payScan q.fst u e t w

end NR15.Root.DNS.Stack
