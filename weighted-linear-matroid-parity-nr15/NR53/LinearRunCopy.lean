import NR53.PaidLoop

/-! An extensional specification of a rectangular copy. The program uses nested loops and does not divide indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flat
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*}
  {k w i h : ℕ} {a : I → X} {b : X → Y} {u v : X → ℕ} {f : X → ℕ → ℕ → Y} {T : I → ℝ}

def addr (f : ℕ → ℕ → Y) (w p : ℕ) := f (p / w) (p % w)
def image (b : Y) (h w : ℕ) (f : ℕ → ℕ → Y) := tab b (w*h) (addr f w)

theorem valid (r : k < h) (l : i < w) : w*k+i < w*h := by
  have z := Nat.mul_le_mul_left w (show k+1 ≤ h from r)
  rw [Nat.mul_add,Nat.mul_one] at z
  omega

theorem address (f : ℕ → ℕ → Y) (k : ℕ) (l : i < w) :
    addr f w (w*k+i) = f k i := by
  rw [addr,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem read (b : Y) (f : ℕ → ℕ → Y) (r : k < h) (l : i < w) :
    image b h w f (w*k+i) = f k i :=
  (tab_in _ _ (valid r l)).trans (address f k l)

def taken (b : Y) (w k : ℕ) (f : ℕ → ℕ → Y) (i : ℕ) :=
  tab b (w*k+i) (addr f w)

theorem put (b : Y) (k : ℕ) (f : ℕ → ℕ → Y) (l : i < w) :
    store (taken b w k f i) (w*k+i) (f k i) = taken b w k f (i+1) := by
  unfold taken
  rw [← address f k l,tab_succ,Nat.add_assoc]

theorem next (b : Y) (w k : ℕ) (f : ℕ → ℕ → Y) :
    taken b w k f w = image b (k+1) w f := by
  rw [taken,image,Nat.mul_add,Nat.mul_one]

/-! Fill one row at a time by single writes, including the empty rectangle. -/
def step (b : X → Y) (v : X → ℕ) (f : X → ℕ → ℕ → Y) (x : X) (j : ℕ) :=
  image (b x) j (v x) (f x)

theorem row (a : I → X) (r : I → ℕ) (b : X → Y) (hv : Fixed F v)
    (h : Fixed F (fun z : X × ℕ × ℕ => f z.1 z.2.1 z.2.2)) :
    Paid F (fun i => ((a i,r i),step b v f (a i) (r i)))
      (fun i => step b v f (a i) (r i+1)) (fun i => (v (a i):ℝ)+1) := by
  let w := fun i => v (a i)
  let p := fun i => ((a i,r i),step b v f (a i) (r i))
  let s := fun i => taken (b (a i)) (w i) (r i) (f (a i))
  have g := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have y := Fixed.var (F:=F) (X:=(((X × ℕ) × Mem Y) × ℕ) × Mem Y)
  have x := y.fst.fst.fst.fst
  have j := y.fst.fst.fst.snd
  have t := y.snd.put (((x.seq hv).times j).inc y.fst.snd) ((x.pair (j.pair y.fst.snd)).seq h)
  have u : Budget (fun i => (w i:ℝ)+1) := fun _ => by simp
  have z : Paid F p (fun i => s i (w i)) (fun i => (w i:ℝ)+1) := by
    refine Paid.loop (n:=w) (s:=s) (U:=fun _ => 1) u (fun _ => le_rfl) 1
      (fun i => by simp) ((g.fst.fst.seq hv).paid p u) (g.snd.paid p u) ?_
    exact (t.paid (fun j : Tick w => ((p j.1,j.2.val),s j.1 j.2.val)) (fun _ => le_rfl)).congr
      (fun j => put _ _ _ j.2.isLt)
  exact z.congr (fun _ => next _ _ _ _)

theorem copy (a : I → X) (hb : Fixed F b) (hu : Fixed F u) (hv : Fixed F v)
    (h : Fixed F (fun z : X × ℕ × ℕ => f z.1 z.2.1 z.2.2))
    (t : Budget T) (m : ∀ i, (u (a i):ℝ)*(v (a i)+1:ℝ) ≤ T i) :
    Paid F a (fun i => image (b (a i)) (u (a i)) (v (a i)) (f (a i))) T := by
  apply Paid.loop (n:=fun i => u (a i)) (s:=fun i => step b v f (a i))
    (U:=fun i => (v (a i):ℝ)+1) t (fun _ => by simp) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact m i) (hu.paid a t)
  · exact (hb.empty.paid a t).congr (by intro i;funext j;simp [step,image])
  exact row _ _ b hv h

end NR53.Flat
