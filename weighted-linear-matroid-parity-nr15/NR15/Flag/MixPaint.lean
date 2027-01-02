import NR15.Flag.Mix
/-! A pair of mixed rectangle writes. The source of the two
writes can be two different batched programs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

def Aligned (a : Shelf) (P : Reg F N) :=
  ∀ c i v, P c i v → ∀ e, member a e i → P e i v

def slice (B : Form F N) (P Q : Reg F N) (c : Bool) (G : Grid F) :=
  ∀ i u, P (!c) i u → ∀ j v, Q c j v → G i j = B u v

def applyAt (a b : Shelf) (c : Bool) (g G : Grid F) :=
  Tile.paste (get a (!c)) (get b c) g G

def paint (a b : Shelf) (g h G : Grid F) :=
  applyAt a b true h (applyAt a b false g G)

variable {M : Grid F}
theorem painted (v : member a (!c) i) (w : member b c j) :
    applyAt a b c H G i j = H i j := by
  rw [applyAt,Tile.value,ite_eq_left ⟨v,w⟩]

theorem still (p : ¬(member a (!c) i ∧ member b c j)) :
    applyAt a b c H G i j = G i j := by
  rw [applyAt,Tile.value]
  exact ite_eq_right p

theorem written (x : Records a P) (y : Records b Q) (p : Aligned a P) (q : Aligned b Q)
    (l : slice B P Q false A) (r : slice B P Q true H) :
    Covers B P Q (paint a b A H G) := by
  intro c i u h j v e
  rw [paint]
  by_cases m : member a (!true) i ∧ member b true j
  · rw [painted m.1 m.2]
    exact r i u (p _ _ _ h _ m.1) j v (q _ _ _ e _ m.2)
  rw [still m]
  cases c
  · rw [painted (x.here h) (y.here e)]
    exact l _ _ h _ _ e
  exact (m ⟨x.here h,y.here e⟩).elim

theorem left_quiet (x : ∀ e, ¬member a e i) :
    paint a b A H G i j = G i j := by
  rw [paint,still (c:=true) (fun w => x _ w.1),still (c:=false) (fun w => x _ w.1)]

theorem right_quiet (x : ∀ e, ¬member b e j) :
    paint a b A H G i j = G i j := by
  rw [paint,still (c:=true) (fun w => x _ w.2),still (c:=false) (fun w => x _ w.2)]

theorem Covers.left_quiet (z : Covers B P Q G) (x : Away P a) :
    Covers B P Q (paint a b A H G) := by
  intro c i u h j v e
  rw [Mix.left_quiet (x _ _ _ h)]
  exact z c i u h j v e

theorem Covers.right_quiet (z : Covers B P Q G) (x : Away Q b) :
    Covers B P Q (paint a b A H G) := by
  intro c i u h j v e
  rw [Mix.right_quiet (x _ _ _ e)]
  exact z c i u h j v e

end NR15.Flag.Aux.Mix
