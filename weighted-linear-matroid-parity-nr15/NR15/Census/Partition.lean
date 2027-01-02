import NR15.Census.Bound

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
open Panel
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}

theorem portion (p : Size (tall u) (short u) M q (scale u)) (w : Mem ℕ)
    (b : Board) (j : ℕ) :
    Within M q b w (cut (profile u b) j) (cut (profile u b) (j+1)) := by
  have y : weight (profile u b) ≤ scale u * q * tall u :=
    (mul_comm _ _).le.trans (Nat.mul_le_mul_right _ p.dark)
  refine ⟨group (j:=j) ?_ (Nat.mul_le_mul_right (short u) p.all : weight (profile u b) ≤ _),
    group (j:=j) ?_ y,group (j:=j) ?_ y⟩
  · intro i t₀
    obtain ⟨e,r,h⟩ := mem_pane.mp t₀
    exact ⟨(Gate.row.mp e).1,r,h,le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)⟩
  · intro i t₀
    obtain ⟨t₀,z⟩ := mem_dark.mp t₀
    obtain ⟨e,r,h⟩ := mem_pane.mp t₀
    have v₁ : shadow b i = true := by simp [shadow,(Gate.row.mp e).2,z]
    refine ⟨(Gate.row.mp e).1,r,h,?_⟩
    dsimp only [partCost,profile];rw [ite_eq_left v₁]
    omega
  intro i t₀
  obtain ⟨t₀,z⟩ := mem_dark.mp t₀
  obtain ⟨e,r,h,_⟩ := sight.mp t₀
  refine ⟨in_sites e,r,h,?_⟩
  dsimp only [partCost,profile]
  rw [ite_eq_left (show (Alight.chosen b i && ink b i) = true by simp [Alight.chosen_iff,e,z])]
  exact Nat.le_add_left ..

theorem sliced (p : Size (tall u) (short u) M q (scale u)) (w : Mem ℕ) (b : Board) :
    Sliced M q b w (balanced u b) := by
  intro j l
  unfold balanced
  rw [edge _ l.le,edge _ l]
  exact portion p w b j

def scanCost (z : Profile) := (segments z.1.1+1)*(extent z.1.2+1)

theorem quick_cut :
    Quick F (fun z : Profile × ℕ => extent z.1.1.2) (fun z => cut z.1 z.2) := by
  let s := fun z : Profile × ℕ => fun i => (mass z.1 i,seek test z i)
  let r := fun z : ((Profile × ℕ) × ℕ) × ℕ × ℕ =>
    (z.2.1 + partCost z.1.1.1 z.1.2, if scale z.1.1.1.1.1 * z.2.1 < z.1.1.2 * weight z.1.1.1
      then z.1.2+1 else z.2.2)
  have h : Quick F (fun z : Profile × ℕ => extent z.1.1.2)
      (fun z => s z (extent z.1.1.2)) := by
    refine Quick.loop (n:=fun z : Profile × ℕ => extent z.1.1.2) (s:=s) (r:=r) (d:=fun _ => 0)
      (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by unfold r;circuit)) ?_ (by simp)
    · simp only [s,mass,sum_range_zero,seek];circuit
    intro x i k
    simp only [s,mass,seek,test,decide_eq_true_eq,r,sum_range_succ]
  exact ((Quick.fixed _ (Fixed.var (F:=F) (X:=Profile × ℕ))).pair h).thenFixed
    (g:=fun z => max (sources z.1.1.1.2) z.2.2) (by circuit)


theorem quick_divide : Quick F scanCost divide := by
  let f := fun z : Profile => segments z.1.1
  have t := Quick.fixed (F:=F) scanCost (show Fixed F f by unfold f;circuit)
  exact t.pair (table (n:=fun z => f z+1) (b:=fun z => extent z.1.2) (z:=fun _ => 0)
    (by unfold f;circuit) (by circuit) quick_cut)

def time (u : Spec) (b : Board) := (segments u+1)*(extent b+1)
theorem quick_balanced : Quick F (fun z : Spec × Board => time z.1 z.2)
    (fun z => balanced z.1 z.2) := by
  let n := fun z : Spec × Board => time z.1 z.2
  have y : ∀ z, extent z.2 ≤ n z := by
    intro z;unfold n time;rw [add_mul,one_mul];omega
  have z := Quick.fixed (F:=F) n Fixed.var
  exact (z.pair (z.second.after quick_chosen y)).after quick_divide (fun _ => le_rfl)

theorem length (u : Spec) (b : Board) : (balanced u b).1 = 3*scale u+1 := rfl

theorem short_length (u : Spec) (b : Board) (e : 0 < scale u) :
    (balanced u b).1+1 ≤ 10*scale u := by rw [length];omega

end Census
end NR15.Gate
