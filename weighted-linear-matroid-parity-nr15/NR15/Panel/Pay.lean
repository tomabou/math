import NR15.Panel.Sequence

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}

def LocalAll (σ : ℕ) (c b : Board) (D : Factors F) (n : ℕ) (d : Split) (p : Mem (Page F)) :=
  ∀ j < d.1, Good σ (p j) ∧ Local c b D n (bar d j) (bar d (j+1)) (p j)
def Sliced (M q : ℕ) (c : Board) (w : Mem ℕ) (d : Split) :=
  ∀ j < d.1, Within M q c w (bar d j) (bar d (j+1))

theorem paid_blocks (p : Prices k δ N M q σ m K φ ψ)
    (h : Moves b D c D' x y P E B Y)
    (z : ∀ i, mask i = true ↔ i ∈ P) (g : Swapped c E s₀)
    (d₀ : Loaded b D c D' n P E Y payload)
    (a₄ : LocalAll σ c b D n d pages) (cut : Division c d)
    (e : Sliced M q c w d) (h₁ : upper c D' w)
    (f : extent c ≤ N) (k₁ : P.card ≤ K) :
    ∃ a T, sequence k δ (route σ m d c w pages (tools n mask s₀ payload)) a T ∧
      SeenAll σ c D' d a ∧
      T + deposit ψ d a ≤ 1 + d.1 * φ + P.card * ψ + deposit ψ d pages := by
  let v := route σ m d c w pages (tools n mask s₀ payload)
  have t (j) (l : j < d.1) :
      ∃ a T, issued k δ (one (v,j)) σ φ ψ (localCount P d j)
        c D' (bar d j) (bar d (j+1)) a T :=
    issue p h z g d₀ (a₄ j l).2 (a₄ j l).1 (e j l) h₁ f (cut.high l) k₁
  choose! a T u₁ using t
  let a' := tab (emptyPage F) d.1 a
  have q₁ : 0 ≤ ∑ j ∈ range d.1, T j :=
    sum_nonneg (fun j l => zero_le_one.trans (u₁ j (mem_range.mp l)).1)
  refine ⟨a',1+∑ j ∈ range d.1, T j,
    ⟨le_add_of_nonneg_right q₁,T,a,fun j l => ⟨(u₁ j l).1,(u₁ j l).2.1⟩,
      le_add_of_nonneg_left zero_le_one,rfl⟩,?_,?_⟩
  · intro j l;rw [show a' j = a j from tab_in _ _ l]
    exact ⟨(u₁ j l).2.2.1,(u₁ j l).2.2.2.1⟩
  have y₁ : (∑ j ∈ range d.1, T j) + deposit ψ d a' =
      d.1*φ + (∑ j ∈ range d.1, (localCount P d j:ℝ))*ψ + deposit ψ d pages := by
    unfold deposit
    have c₁ : (d.1:ℝ)*φ = ∑ _j ∈ range d.1, φ := by simp
    rw [← sum_add_distrib,sum_mul,c₁,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j l
    have t₁ := mem_range.mp l
    rw [show a' j = a j from tab_in _ _ t₁,(u₁ j t₁).2.2.2.2]
    change φ + ((len (pages j):ℝ)+_)*ψ = _
    ring
  have y₂ : (∑ j ∈ range d.1, (localCount P d j:ℝ)) ≤ P.card := by
    exact_mod_cast le_trans (pieces cut P le_rfl) (card_le_card (filter_subset ..))
  linarith only [y₁,mul_le_mul_of_nonneg_right y₂ p.slope]

end Panel
end NR15.Gate
