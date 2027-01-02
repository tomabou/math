import NR15.Ridge.Stripe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}

def FixedCells (a c : Deck F n) (δ : Fin n → ℕ) :=
  ∀ i d, d < high a i → cell (c.pole i) (d+δ i) = cell (a.pole i) d

theorem cells (g : Fin n → Prop) (hit : ∀ i, g i → Raised a b i)
    (off : ∀ i, ¬g i → Still a b i) : FixedCells a b (add g) := by
  intro i d l
  rw [add]
  split
  next e => exact cell_step (hit i e).prev l
  next e => simp only [Nat.add_zero,cell,(off i e).2]

def Stable (r : Stroke F n) :=
  FixedCells r.left r.peak r.rise ∧ FixedCells r.right r.peak r.fall

theorem stable (w : Look A z P) : Stable (stroke w) :=
  ⟨cells _ (fun _ t => (rise w t).1) (fun _ t => (stay w t).1),
    cells _ (fun _ t => (open_yes w t).1) (fun _ t => (open_no w t).1)⟩

theorem preserved (w₀ : r₀.Valid) (g : Stable r₀)
    (s : d < high r₀.left i) (h : d + r₀.rise i = t + r₀.fall i) :
    t < high r₀.right i ∧ point r₀.left i d = point r₀.right i t ∧
      cell (r₀.left.pole i) d = cell (r₀.right.pole i) t := by
  have l : t < high r₀.right i := by have e := w₀.height i;omega
  have e := w₀.zone_eq s.le h
  exact ⟨l,Prod.ext e.2.2 e.2.1,by rw [← g.1 i d s,h,g.2 _ _ l]⟩

theorem Trail.survivor (g : Trail a b L₁) (v : ∀ r ∈ L₁, Stable r)
    (s₀ : width a b L₁ i ≤ d) (s : d < high a i) (e : high a i + t = high b i + d) :
    t < high b i ∧ point a i d = point b i t ∧
      cell (a.pole i) d = cell (b.pole i) t := by
  induction g generalizing d with
  | nil =>
    have u : t = d := Nat.add_left_cancel e
    subst t;exact ⟨s,rfl,rfl⟩
  | @cons b r L w h ih =>
    let k := d + r.rise i - r.fall i
    rw [Trail.step w i h] at s₀
    have f : d + r.rise i = k + r.fall i := by unfold k; omega
    obtain ⟨l,u,y⟩ := preserved w (v r List.mem_cons_self) s f
    obtain ⟨z,o,a⟩ := ih (fun _ p => v _ (List.mem_cons_of_mem _ p))
      (d:=k) (by omega) l (by have c := w.height i;omega)
    exact ⟨z,u.trans o,y.trans a⟩


end NR15.Ridge
