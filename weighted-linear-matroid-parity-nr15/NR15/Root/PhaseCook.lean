import NR15.Root.StockGap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Vault Port
variable {F : Type} [Field F] [DecidableEq F] {G R h q n m o k j : ℕ}
    {ε : ℝ} {v : View F} {y y' : Answer} {D D' : Factors F}

abbrev Plate (F : Type) := Answer × Factors F
abbrev Pair (F : Type) := Plate F × Plate F
abbrev Batch (F : Type) := (View F × Answer) × Plate F
abbrev Output (F : Type) := Stack × Product F × Factors F

def cookArg (x : Batch F) : Make F :=
  (x.2.2,via x.1.1 x.2.1 x.1.2,2*total x.1.1+1)

theorem quick_cookArg : Quick F (fun x : Batch F => 2*total x.1.1) cookArg :=
  Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair (quick_via.compose
    (show Fixed F (fun x : Batch F => (x.1.1,x.2.1,x.1.2)) by circuit))
    (Quick.fixed _ (by circuit)))

def press (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Batch F) (Output F) :=
  (Job.fast _ _ quick_cookArg).seq <|
    ((cook F u).along _root_.id (by circuit)).seq
      (Job.step (fun x => (x.1.2.1,x.2)) (by circuit))

def pressed (x : Batch F) : Output F :=
  let t := cookArg x
  (t.2.1,cooked t.1 t.2.1 t.2.2)

def fee (ε : ℝ) (x : Batch F) :=
  let t := cookArg x
  menu ε t.2.1.1 (Port.width t.1) t.2.2

theorem press_runs (u : 0 < ε) (x : Batch F)
    (p : 0 < (cookArg x).2.1.1) (q : (cookArg x).2.1.1 ≤ (cookArg x).2.2)
    (h : fee ε x ≤ n) : (press F u).Runs x (pressed x) n := by
  have b : 2*total x.1.1+1 ≤ n := by
    simp only [fee,cookArg,menu] at h
    refine le_trans ?_ h
    exact le_trans (Nat.le_succ _)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_succ _)))
  exact ⟨cookArg x,⟨rfl,b⟩,(cookArg x,(pressed x).2),⟨rfl,cook_runs u p q h⟩,
    ⟨rfl,Nat.succ_pos _ |>.trans_le b⟩⟩

def compress (R G : ℕ) : Bool := decide (G^5 < R)
def early (R G : ℕ) : Bool := decide (G^8 < R)
def changeBase (R G W : ℕ) : Bool := (!early R G) && decide (R < W^2)
def replace (R G W : ℕ) : Bool :=
  if early R G then !Short.useLight R G W else decide (R < W^2)

theorem fixed_compress : Fixed F (fun x : ℕ × ℕ => compress x.1 x.2) :=
  (Fixed.right.seq (Short.power 5)).lt Fixed.left

theorem fixed_early : Fixed F (fun x : ℕ × ℕ => early x.1 x.2) :=
  (Fixed.right.seq (Short.power 8)).lt Fixed.left

theorem fixed_change : Fixed F (fun x : ℕ × ℕ × ℕ => changeBase x.1 x.2.1 x.2.2) := by
  have p := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ)
  exact ((p.fst.pair p.snd.fst).seq fixed_early).neg.both
    (p.fst.lt (p.snd.snd.seq (Short.power 2)))

theorem fixed_replace : Fixed F (fun x : ℕ × ℕ × ℕ => replace x.1 x.2.1 x.2.2) := by
  have p := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ)
  exact ((p.fst.pair p.snd.fst).seq fixed_early).branch Short.fixed_tests.fst.neg
    (p.fst.lt (p.snd.snd.seq (Short.power 2)))

end NR15.Root.Board.Phase
