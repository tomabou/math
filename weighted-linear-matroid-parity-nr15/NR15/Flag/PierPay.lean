import NR15.Flag.PierNames
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type} {T : I → ℝ}

abbrev Request (F : Type) := (Fold.Panel F × Shelf) × (Mem ℕ × Mem Bool) × ℕ × ℕ × Grid F
def reply (u : Request F) :=
  offer u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2.1 u.2.2.2.2
def pull (u : Request F) (b : Bool) : Vault.Pack F :=
  (led u.1.1 u.1.2 b,u.2.2.1,visits u.2.2.1 u.2.2.2.1)
def notes (u : Request F) : Harbor.Dock F :=
  (Summit.load u.1.1 (state u.1.1 u.1.2 false) u.2.2.1 u.2.2.2.1,u.2.1.2)

structure Fits (u : Request F) (t : ℝ) : Prop where
  cabinet : ∀ b, Vault.Fits (pull u b) t
  width : (u.2.2.1:ℝ) ≤ t
  height : (u.2.2.2.1:ℝ) ≤ t
  area : (u.2.2.2.1:ℝ)*(u.2.2.1:ℝ) ≤ t
  logs : (logFactor u.2.2.1:ℝ) ≤ t

variable {a : I → Request F} (g : ∀ i, Fits (a i) (T i))
include g

theorem budget : Budget T := fun i => ((g i).cabinet true).1
theorem paid_led (d : Bool) :
    Paid F a (fun i => led (a i).1.1 (a i).1.2 d) T := by
  let q := fun i => ((a i).1,d)
  let R := (Fold.Panel F × Shelf) × Bool
  have b := budget g
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have t : Fixed F (fun u : R => (Fold.Panel.directory u.1.1).1.1) := by
    unfold R
    circuit
  have h : Fixed F (fun u : R × ℕ => take u.1.1.1 u.1.1.2 u.1.2 u.2) := by
    unfold R take rev dummy
    circuit
  have l : Fixed F (fun _ : R => dummy) := by
    unfold R dummy
    circuit
  have w := (x.fst.pair ((Fixed.bit d).paid a b)).seq (t.payTab l h q b (fun i =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (show 1 ≤ ((pull (a i) d).2.1:ℝ)+1 by simp)).trans ((g i).cabinet d).2.1))
  have f : Fixed F (fun u : (Fold.Panel F × Shelf) × Mem Card =>
      ((u.1.1,0,((u.2,u.1.2.2),fun _ => blank F),
        fun _ => (0,((fun _ => dummy,fun _ => TagTree.leaf 0),fun _ => blank F))) : Vault.Shelf F)) := by
    unfold dummy blank Patch.blank Script.blank
    circuit
  exact (x.fst.pair w).thenFixed f b

theorem paid_dock : Paid F a (notes ∘ a) T := by
  have b := budget g
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have p := (x.snd.snd.fst.thenFixed Fixed.var.asInt b).seq
    (NR53.paid_log F (fun i => (a i).2.2.1) b (fun i => (g i).logs))
  have k := p.thenFixed (Fixed.var.inc (Fixed.num 1)) b
  have c : Fixed F (fun u : ℕ × ℕ =>
      2 + (quota u.1 * 18 + 4 * (u.2*u.1))) := by circuit
  have r := x.snd.snd.snd.fst
  exact ((paid_led g false).pair (x.snd.snd.fst.pair
    (r.pair (k.pair ((r.pair k).thenFixed c b))))).pair x.snd.fst.snd

theorem paid_index :
    Paid F a (fun i => Vault.index (led (a i).1.1 (a i).1.2 true)) T := by
  let U := fun i => ((a i).2.2.1:ℝ)+1
  have u : Budget U := fun i => le_add_of_nonneg_left (by positivity)
  exact (paid_led g true).seq (Vault.paid_index (budget g) u
    (fun i => ((g i).cabinet true).2.1)
    (fun i k l => (Nat.cast_le.mpr (((g i).cabinet true).2.2.1 k l)).trans
      (le_add_of_nonneg_right zero_le_one)))

end NR15.Flag.Ordered.Bottom.Pass.Pier
