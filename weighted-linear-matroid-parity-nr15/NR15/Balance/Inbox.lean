import NR15.Balance.Lifting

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


namespace New

def billOf (u : Spec) := fees (tall u) (short u) (height u) (radix u)
  (short u) (chunk u) (tall u)
def left (b : Board) := tab 0 (extent b) id
def localData (F : Type) [Field F] [DecidableEq F] : Sensor F (Mem (WP.Vector F)) where
  value := fun v j => WP.vec (v j)
  width := fun _ => 0
  cell := Quick.fixed _ (by circuit)

theorem firmData (l : Firm b D) (a₁ : Fit (tall u) (short u) b) (z : i ∈ arrivals b n) :
    WP.Data (vectors u b D n i) (axis b D i) := by
  obtain ⟨v,r⟩ := mem_filter.mp z
  have q := in_sites v
  simp only [vectors,Gather.readout,input,request,tab_in _ _ q,chosen_iff.mpr v,
    decide_eq_true r,Bool.and_self,ite_eq_left rfl]
  have y : Only (rows b) (hue b) (axis b D i) (ink b i) :=
    ⟨fun _ a => (axis_mem a).1,l.pure i (sites_col v)⟩
  exact WP.fill (y.lists a₁.cover) (fun _ _ => load_eq ..)

theorem quoted (r : Rates u D δ k τ) :
    Quoted (billOf u) D δ k (32*τ) := by
  have p₁ := r.frame.big
  refine ⟨by linarith [r.frame.one],?_,?_,?_,?_⟩
  · change (height u:ℝ) ≤ _;linarith [r.frame.one,r.heap]
  · obtain ⟨_,_,x₁,y₁,z₁,p₀⟩ := r.size
    refine ⟨x₁,y₁,z₁,_,p₀,?_⟩
    change product (short u) (chunk u) τ ≤ (short u:ℝ)*chunk u*(32*τ)
    unfold product;exact le_of_eq (by ring)
  · rintro (_|_);exact le_rfl;exact p₁
  rintro (_|_)
  · change short u ≤ 4*tall u;omega
  change tall u ≤ 4*tall u;omega

structure Accurate (u : Spec) (b : Board) (D : Factors F) : Prop where
  firm : Firm b D
  fit : Fit (tall u) (short u) b
  sites : (blackSites b).card ≤ short u
  height : tall u < 2^Gate.height u

theorem Accurate.workable (y : Accurate u b D) (r : Rates u D δ k τ) (n : ℕ) :
    Works (billOf u) b D (left b) δ k (32*τ) (localData F) (vectors u b D n) := by
  refine ⟨⟨y.fit,y.sites,y.firm,?_,r.frame.scale.trans_le r.frame.small,y.height⟩,?_,quoted r,?_⟩
  · intro j v;rw [left,tab_in _ _ (row.mp (Gate.sub _ v)).1]
    exact ⟨tip_le ..,le_rfl⟩
  · intro j v;exact tab_out _ _ v
  simp only [localData,Nat.cast_zero];linarith [r.frame.one]

theorem Accurate.shown (y : Accurate u b D) (n : ℕ) :
    Shown b D n (extent b) ((localData F).value (vectors u b D n)) := by
  intro j v i _ _ _
  obtain ⟨h,l,_⟩ := mem_pane.mp v
  exact congrFun (firmData y.firm y.fit (mem_filter.mpr ⟨h,l⟩)).cells i

end New

end NR15.Gate
