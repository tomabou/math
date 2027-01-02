import NR53.PendingDriver
import NR53.PendingTotal

/-! P.19 and P.26.1. A direction reads at most two original axes. Evaluate an arbitrary pair of directions without modifying the underlying table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

abbrev Ray (F : Type) := (ℕ × ℕ) × F × F
abbrev Basis (F : Type) := Mem (Ray F)
abbrev Offset (F : Type) := Mem (ℕ × F)

def In (n : ℕ) (a : Ray F) := a.1.1 < n ∧ a.1.2 < n
def Fits (n : ℕ) (D : Basis F) := ∀ i < n, In n (D i)

def site (i : ℕ) : Ray F := ((i,i),1,0)
def tilt (i j : ℕ) (v : F) : Ray F := ((i,j),1,v)
def mix (a : Ray F) (x y : F) := a.2.1*x + a.2.2*y
def apply4 (a b : Ray F) (x y u v : F) := mix a (mix b x y) (mix b u v)
def probe (B : Grid F) (a b : Ray F) : F :=
  apply4 a b (B a.1.1 b.1.1) (B a.1.1 b.1.2) (B a.1.2 b.1.1) (B a.1.2 b.1.2)

def express (B : Grid F) (L R : Basis F) : Grid F := fun i j => probe B (L i) (R j)

def straight : Basis F := fun i => site i
def bend (d : Offset F) : Basis F := fun i => tilt i (d i).1 (d i).2
def back (d : Offset F) : Basis F := fun i => tilt i (d i).1 (0 - (d i).2)

theorem site_in (e : i < n) : In n (site i : Ray F) := ⟨e,e⟩

@[simp] theorem probe_sites : probe B (site i) (site j) = B i j := by
  simp [probe,apply4,mix,site]

theorem probe_tilt {a b : F} :
    probe B (tilt i h a) (tilt j k b) =
      B i j + a*B h j + b*B i k + a*b*B h k := by
  dsimp [probe,apply4,mix,tilt]
  ring

theorem probe_congr {a b : Ray F} (u : In n a) (v : In p b)
    (e : ∀ i < n, ∀ j < p, A i j = B i j) : probe A a b = probe B a b := by
  rw [probe,probe,e _ u.1 _ v.1,e _ u.1 _ v.2,e _ u.2 _ v.1,e _ u.2 _ v.2]

theorem probe_transpose (a b : Ray F) :
    probe (fun i j => B j i) a b = probe B b a := by
  dsimp [probe,apply4,mix]
  ring

/-! A charged entry interface. One finite Code term serves all bounded row and column addresses supplied at run time. The mathematical matrix need never be a field of the input. -/
section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}

abbrev Address (rows cols : I → ℕ) := Σ i : I, Fin (rows i) × Fin (cols i)

structure Cells (x : I → X) (rows cols : I → ℕ) (A : I → Grid F) (T : I → ℝ) : Prop where
  budget : Budget T
  lookup : Paid F (fun j : Address rows cols => (x j.1,j.2.1.val,j.2.2.val))
    (fun j => A j.1 j.2.1.val j.2.2.val) (fun j => T j.1)

theorem Cells.board (q : Fixed F z) (x : I → X) (rows cols cap : I → ℕ)
    (v : ∀ i, Valid (rows i) (cols i) (z (x i)))
    (e : ∀ i, Short (rows i) (cols i) (cap i) (z (x i)))
    (h : Budget T) (w : ∀ i, (cap i:ℝ) ≤ T i) :
    Cells x rows cols (fun i => read (z (x i))) T := by
  have t := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  refine ⟨h,?_⟩
  exact read_paid (a:=fun j : Address rows cols => (x j.1,j.2.1.val,j.2.2.val))
    (t.fst.seq q) t.snd.fst t.snd.snd (fun j => h j.1)
    (fun j => ⟨v j.1,e j.1,j.2.1.isLt,j.2.2.isLt⟩) (fun j => w j.1)

theorem Cells.get {i j : X → ℕ} (u : Cells x rows cols A₀ T)
    (v : Fixed F i) (w : Fixed F j) (a : ∀ k, i (x k) < rows k)
    (b : ∀ k, j (x k) < cols k) :
    Paid F x (fun k => A₀ k (i (x k)) (j (x k))) T :=
  (Fixed.var.pair (v.pair w) |>.paid x u.budget).seq
    (u.lookup.pull (fun k => ⟨k,⟨i (x k),a k⟩,⟨j (x k),b k⟩⟩))

theorem Cells.pull {J : Type*} (u : Cells x rows cols A₀ T) (f : J → I) :
    Cells (fun j => x (f j)) (fun j => rows (f j)) (fun j => cols (f j))
      (fun j => A₀ (f j)) (fun j => T (f j)) :=
  ⟨u.budget.pull f,u.lookup.pull (fun j : Address (fun k => rows (f k)) (fun k => cols (f k)) => ⟨f j.1,j.2⟩)⟩

theorem Cells.advance {Y : Type} {y : I → Y} {f : Y → X}
    (u : Cells (fun i => f (y i)) rows cols A₀ T) (v : Fixed F f) :
    Cells y rows cols A₀ T := by
  have t := Fixed.var (F:=F) (X:=Y × ℕ × ℕ)
  exact ⟨u.budget,(((t.fst.seq v).pair t.snd).paid (fun j : Address rows cols => (y j.1,j.2.1.val,j.2.2.val)) (fun j => u.budget j.1)).seq u.lookup⟩

end

end NR53.Held
