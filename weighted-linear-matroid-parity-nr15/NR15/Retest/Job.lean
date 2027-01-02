import NR15.Retest.Close
import NR15.Gate.Compiler
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}

abbrev Setup (X : Type) := ((ℕ × ℕ) × ℕ × ℕ) × (Mem ℕ × Mem Bool × Mem Bool) × X
def setup (n h lo hi : ℕ) (w : Mem ℕ) (B a : Mem Bool) (x : X) : Setup X :=
  (((n,h),lo,hi),(w,B,a),x)
abbrev Job (X : Type) := Setup X × ℕ × Mem ℕ
abbrev Request (X : Type) := Job X × Mem ℕ
def size (v : Setup X) := v.1.1.1
def startRate (n : ℕ) := 4*(n*n)+1
def seedJob (v : Setup X) : Job X := (v,startRate (size v),blank)
def limit (v : Setup X) := 2*v.1.1.2+5
def openJob (v : Job X) := decide (0 < v.2.1)
def halve (t : ℕ) := if t = 1 then 0 else (t+1)/2
def afterJob (v : Job X) (L : Mem ℕ) : Job X := (v.1,halve v.2.1,L)
def offer (v : Job X) (i : ℕ) :=
  if v.1.2.1.2.1 i && decide (v.2.2 i = 0) then v.1.2.1.1 i else 0
def bids (v : Job X) := tab 0 (size v.1) (offer v)
def screen (v : Job X) := panel (size v.1) v.1.1.2.1 v.1.1.2.2 v.1.1.1.2 v.2.1
  v.1.2.1.1 v.1.2.1.2.2 v.1.2.2 (bids v)
def feed (r : Request X) (y : Y) :=
  let v := r.1
  card (size v.1) v.1.1.2.1 v.1.1.2.2 v.1.2.1.2.1 v.1.2.1.1 v.1.2.2 y v.2.1 r.2 v.2.2

theorem quick_screen : Quick F (fun v : Job X => size v.1) screen := by
  let len := fun v : Job X => size v.1
  have g : Quick F len bids :=
    Gate.tab_quick (n:=len) (z:=fun _ => 0) (f:=fun x => offer x.1 x.2)
      (by unfold len;circuit) (by circuit) (by circuit)
  let m := fun v : Job X × Mem ℕ =>
    panel (size v.1.1) v.1.1.1.2.1 v.1.1.1.2.2 v.1.1.1.1.2 v.1.2.1
      v.1.1.2.1.1 v.1.1.2.1.2.2 v.1.1.2.2 v.2
  exact ((Quick.fixed len Fixed.var).pair g).thenFixed (show Fixed F m by unfold m;circuit)

theorem Interval.window (I : Interval S B w n lo hi) :
    Window S (rest S L) w (bids (setup n h lo hi w B a x,t,L)) n lo hi := by
  refine ⟨filter_subset ..,I.within,?_,I.order,I.stop,I.cut⟩
  intro i v
  have l : i < n := (mem_Ico.mp v).2.trans_le I.stop
  exact (tab_in 0 (offer (setup n h lo hi w B a x,t,L)) l).trans (by
    change (if B i && decide (L i = 0) then w i else 0) = _
    simp only [marked,rest,mem_filter,Bool.and_eq_true,decide_eq_true_eq,I.opened _ v])


end NR15.Sponsor
