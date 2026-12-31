import Rank2.Large.PanelChange

/-! Loop invariant for the two counters. A rank increase keeps
all earlier panel payments. Passing the current panel either adds
one payment or completes an upper certificate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U]
  [Field K] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
variable {x' : Fin m → K}

def Earlier (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (i : Fin c) (y : History m s q I J B K) :=
  ∀ k : Fin c, k.val < i.val → Paid P D y k

structure State (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (A : C × Bool → Matrix U (Line m) K)
    (i : Fin c) (j : ℕ) (x : Fin m → K) (t : Control m s I J C U K)
    (y : History m s q I J B K) : Prop where
  controls : t.Sound P M g b D A i
  log : y.Sound P g b D t
  tested : Earlier P D i y
  position : Position D M.S t.W x g b j P.batchSize
  steps : j ≤ P.steps

def Judged (P : Program d m s q c I J C U B) (M : Label m C)
    (D : Instance m I J K) (i : Fin c) (y : History m s q I J B K) :=
  Paid P D y i ∧ ((∀ k, Paid P D y k) → response D.L D.C D.R M.S ≤ P.rate)

def Decision (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (A : C × Bool → Matrix U (Line m) K)
    (i : Fin c) (j : ℕ) (x : Fin m → K) (t : Control m s I J C U K)
    (y : History m s q I J B K) : Bool → Prop
  | true => State P M g b D A i (j+1) x t y
  | false => State P M g b D A i j x t y ∧ Judged P M D i y

def Verdict (D : Instance m I J K) (S : Finset (Fin m)) (g : Gauge K) (b target rate : ℕ)
    (x : Fin m → K) : Bool → Prop
  | true => Within S x ∧ Stage.Bounded g b x ∧ Transfer.regular D.C (Pencil.scales x) ∧
    target ≤ (D.value x).rank
  | false => response D.L D.C D.R S ≤ rate

omit [Fintype U] [DecidableEq U] in
theorem Earlier.later (h : Earlier P D i y) (h' : y.Next y') : Earlier P D i y' :=
  fun k hk Z hz => h k hk Z (h'.levels.mono.trans hz)

omit [Fintype U] [DecidableEq U] in
theorem Earlier.more (h : Earlier P D i y) (hp : Judged P M D i y) (hi : i'.val = i.val+1) :
    Earlier P D i' y := by
  intro k hk
  by_cases he : k = i
  · subst k; exact hp.1
  · exact h k (by have := mt Fin.ext he; omega)

omit [Fintype U] [DecidableEq U] in
theorem Earlier.complete (h : Earlier P D i y) (hp : Judged P M D i y)
    (hi : ¬ i.val+1 < c) : response D.L D.C D.R M.S ≤ P.rate := by
  apply hp.2
  intro k
  by_cases he : k = i
  · subst k; exact hp.1
  · exact h k (by have := mt Fin.ext he; omega)

theorem State.finish (h : State P M g b D A i P.steps x t y) :
    Verdict D M.S g b P.steps P.rate x true :=
  ⟨fun k hk => h.position.within k (mt (@h.position.sub k) hk),h.position.small,
    h.position.regular,h.position.rank⟩

theorem State.pay (h : State P M g b D A i j x t y) (hy : y.Next y')
    (hs : y'.Sound P g b D t) (hl : Result P M g b D i j x t y' x' none) :
    Decision P M g b D A i j x' t y' false := by
  rw [Result] at hl
  rw [hl.1]
  exact ⟨⟨h.controls,hs,h.tested.later hy,h.position,h.steps⟩,hl.2⟩

theorem State.more (h : State P M g b D A i j x t y) (hp : Judged P M D i y)
    (hi : i'.val = i.val+1) (hw : t'.W = t.W)
    (ht : t'.Sound P M g b D A i') (hs : y.Sound P g b D t') :
    State P M g b D A i' j x t' y :=
  ⟨ht,hs,h.tested.more hp hi,by rw [hw]; exact h.position,h.steps⟩

theorem State.move (h : State P M g b D A i j x t y) (hj : j < P.steps)
    (hy : y.Next y'') {W : Finset (Fin m)}
    (hx : Position D M.S W x' g b (j+1) P.batchSize) (hw : t'.W = W)
    (ht : t'.Sound P M g b D A i) (hs : y''.Sound P g b D t') :
    Decision P M g b D A i j x' t' y'' true :=
  ⟨ht,hs,h.tested.later hy,by rw [hw]; exact hx,hj⟩

end Rank2.Large.Trial
