import NR53.AlarmBuild
import NR53.AlarmShapeCost

/-! Initialization pays for tabulating the clock pairs and for inserting every leaf into the two trees. The source heaps start with zero default cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}
variable {a₁ : X → Twin (Mem ℤ)} {v₁ : X → Mem ℤ} {u : X → Plan} {Q₁ : X → Clocks}

theorem base_paid (r : Fixed F m₁) (p : Fixed F v₁)
    (b : Budget T) (e : ∀ i, (m₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => baseClocks (m₁ (x i)) (v₁ (x i))) T := by
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  refine Paid.tabulate (f:=fun i j => (1,progress 0 (v₁ (x i) j)))
    (U:=fun _ => 1) b (fun _ => le_rfl) 1 (by simpa using e) (r.paid x b)
    (((Fixed.num 0).pair (Fixed.int 0)).paid x b) ?_
  exact ((Fixed.num 1).pair (fixed_progress (Fixed.num 0)
    ((v.fst.seq p).get v.snd))).paid _ (fun _ => le_rfl)

theorem start_paid (l : Fixed F u) (a : Fixed F Q₁)
    (s : ∀ i, Sized (u (x i))) (b : Budget T)
    (h : ∀ i j, width (u (x i)) j*((depth (u (x i)) j:ℝ)+1) ≤ T i) :
    Paid F x (fun i => start (u (x i)) (Q₁ (x i))) T := by
  have v := l.snd.fst
  have q := l.snd.snd
  exact (begin_paid v.snd.fst a.fst v.snd.snd (fun i => s i true) b
    (fun i => h i true)).pair
    (begin_paid q.snd.fst a.snd q.snd.snd (fun i => s i false) b (fun i => h i false))

def launch (m n h : ℕ) (Y : Twin (Mem ℤ)) :=
  let u := layout m n h Y
  (u,start u (startClocks m n Y))

attribute [local irreducible] start design startClocks
theorem launch_paid (p : Fixed F a₁) (r : Fixed F m₁) (s : Fixed F i₁) (t : Fixed F t₁)
    (b : Budget T) (e : ∀ i, (m₁ (x i):ℝ) ≤ T i) (l : ∀ i, (i₁ (x i):ℝ) ≤ T i)
    (d : ∀ i, (extra (i₁ (x i)):ℝ) ≤ T i) (q : ∀ i, (extra (m₁ (x i)):ℝ) ≤ T i)
    (h : ∀ i j, let u := layout (m₁ (x i)) (i₁ (x i)) (t₁ (x i)) (a₁ (x i));
      width u j*((depth u j:ℝ)+1) ≤ T i) :
    Paid F x (fun i => launch (m₁ (x i)) (i₁ (x i)) (t₁ (x i)) (a₁ (x i))) T := by
  have m := bound_paid p r s t b e l
  have c := design_paid (e₁:=fun a => bound (m₁ a) (i₁ a) (t₁ a) (a₁ a)) r s b m d q
  have y := (base_paid s p.snd b l).pair (base_paid r p.fst b e)
  unfold launch layout startClocks
  refine c.pair ((c.pair y).seq ?_)
  exact start_paid Fixed.left Fixed.right (fun _ => right_size) b h

end NR53.Alarm
