import NR15.Loom.Expense
import NR15.Loom.Fill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

structure Limit (x : Front.Data F) (v : ℝ) : Prop where
  width : x.1.2 ≤ x.1.1
  named : ∀ i < x.1.1, x.2.1 i < x.1.1
  price : (fee x:ℝ) ≤ v

variable {v : ℝ}
namespace Limit
theorem of_sound (p : Scan.Sound x) (u : (fee x:ℝ) ≤ v) : Limit x v :=
  ⟨p.valid,fun i t => (p.names i t).1,u⟩

theorem big (g : Limit x v) : (x.1.1:ℝ) + 1 ≤ v := by
  apply le_trans _ g.price
  exact_mod_cast Nat.le_add_right _ _

theorem one (g : Limit x v) : 1 ≤ v := by linarith [g.big,Nat.cast_nonneg (α:=ℝ) x.1.1]
theorem total (g : Limit x v) : (x.1.1:ℝ) ≤ v := by linarith [g.big]
theorem black (g : Limit x v) : (x.1.2:ℝ) ≤ v :=
  (Nat.cast_le.mpr g.width).trans g.total

theorem bill (g : Limit x v) : (size (atlas x):ℝ) ≤ (3:ℕ)*v := by
  apply le_trans (Nat.cast_le.mpr (count (x:=x) (fun i t => g.named i (t.trans_le g.width))))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left g.price (by positivity)
end Limit

def rare (x : Front.Data F) (b : Grid F) :=
  ∀ i < x.1.2, ∀ j < x.1.1, x.2.1 i = x.2.1 j → b i j = 0

theorem pay_grid {s : ι → X} {d : X → Front.Data F} {g : (X × ℕ) × ℕ → F}
    (p : Fixed F d) (u : Fixed F g) (w : ∀ i, Limit (d (s i)) (T i))
    (a : ∀ i, rare (d (s i)) (fun j k => g ((s i,j),k))) :
    Paid F s (fun i => rectangle (d (s i)).1.2 (d (s i)).1.1
      (fun j k => g ((s i,j),k))) T := by
  have b : Budget T := fun i => (w i).one
  have t := Paid.input.pair ((p.paid _ b).seq (pay_atlas _
    b (fun i => (w i).total) (fun i => (w i).black)))
  have z := Fixed.var (F:=F) (X:=((X × Layout) × ℕ) × ℕ)
  have e := ((z.fst.fst.fst.pair z.fst.snd).pair z.snd).seq u
  let U := fun i => (3:ℕ)*T i
  have e' : Budget U := fun i => by unfold U; push_cast; linarith [b i]
  exact (t.seq ((pay_fill Fixed.right e e' (fun i => (w i).bill)).grow 3 (fun _ => le_rfl))).congr
    (fun i => wrote (fun j h k v l r => a i j h k v (l.trans r.symm)))


end NR15.Loom
