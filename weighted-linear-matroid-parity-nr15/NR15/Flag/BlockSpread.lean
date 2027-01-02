import NR15.Root.Spread
import NR15.Root.WireSide

/-! Extract or modify a sparse rectangular slice, with products of
the actual two enumeration lengths as running time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
variable {F I X Y : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {a : ι → X}
    {l r : X → Stack} {b : X → Mem Y} {g : X × ℕ → Y}


def addresses (l : X → Stack) (a : ι → X)
    (i : Tick fun j => (l (a j)).1) := (a i.1, (l (a i.1)).2 i.2.val)

theorem spread (fl : Fixed F l) (fb : Fixed F b) (t : Budget T)
    (u : Budget U) (w : ∀ i, ((l (a i)).1:ℝ) * U i ≤ T i)
    (pg : Paid F (addresses l a) (g ∘ addresses l a) (fun i => U i.1)) :
    Paid F a (fun i => Stack.spread (l (a i)) (b (a i)) (fun j => g (a i,j))) T := by
  let v := fun i => Stack.fill (l (a i)) (b (a i)) (fun j => g (a i,j))
  refine Paid.loop (s:=v) t u 1 (by simpa using w) (fl.fst.paid _ t) (fb.paid _ t) ?_
  have d := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have j := (d.fst.fst.seq fl).snd.get d.fst.snd
  have e := d.fst.fst.pair j
  have f : Fixed F (fun z : ((X × ℕ) × Mem Y) × Y =>
      store z.1.2 ((l z.1.1.1).2 z.1.1.2) z.2) := Fixed.var.fst.snd.put (Fixed.var.fst.seq j) Fixed.var.snd
  exact (Paid.input.pair ((e.paid _ (fun i => u _)).seq pg)).thenFixed f (fun i => u _)

def block (s t : Stack) (m : Mem (Mem Y)) (f : ℕ → ℕ → Y) :=
  Stack.spread s m fun i => Stack.spread t (m i) (f i)

theorem block_at {s t : Stack} {m : Mem (Mem Y)} {f : ℕ → ℕ → Y}
    {i j : ℕ} : block s t m f i j =
      if i ∈ support s ∧ j ∈ support t then f i j else m i j := by
  unfold block
  by_cases p : i ∈ support s
  · rw [Stack.spread_on p]
    by_cases q : j ∈ support t
    · rw [Stack.spread_on q,ite_eq_left ⟨p,q⟩]
    rw [Stack.spread_off q,ite_eq_right fun e => q e.2]
  rw [Stack.spread_off p,ite_eq_right fun e => p e.1]

theorem pay_block {m : X → Mem (Mem Y)} {f : (X × ℕ) × ℕ → Y}
    (fl : Fixed F l) (fr : Fixed F r) (fm : Fixed F m) (ff : Fixed F f)
    (t : Budget T) (w : ∀ i, ((l (a i)).1:ℝ) * ((r (a i)).1 + 1) ≤ T i) :
    Paid F a (fun i => block (l (a i)) (r (a i)) (m (a i)) (fun v j => f ((a i,v),j))) T := by
  let u := fun i => ((r (a i)).1:ℝ) + 1
  have hu : Budget u := by intro i; unfold u; simp
  have q := Fixed.var (F:=F) (X:=X × ℕ)
  let v := fun z : X × ℕ => Stack.spread (r z.1) (m z.1 z.2) (fun j => f (z,j))
  apply spread (g:=v) fl fm t hu w
  exact Stack.pay_spread ff (q.fst.seq fr)
    ((q.fst.seq fm).get q.snd) (fun i => hu i.1) fun i => le_add_of_nonneg_right zero_le_one

end NR15.Flag.Numerical
