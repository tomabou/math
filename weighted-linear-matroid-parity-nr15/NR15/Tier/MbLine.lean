import NR15.Tier.MaBlocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

open NR53.Skew

def sway (m d : ℕ) (op : Sparse.Diagonal F) (X : Grid F) : Grid F :=
  rectangle m d fun k i => (op i).2.1 * X k i + (op i).2.2 *
    (if (op i).1 < d then X k (op i).1 else 0)

theorem line_trim (h : Block d G) (p : ∀ i, Line op G i) (a : k < m)
    (w : View d (X k) x) : View d (sway m d op X k) (G *ᵥ x) := by
  intro i b
  have c : (G *ᵥ x) i = (G *ᵥ trim n d (X k)) i := by
    rw [w.eqn,Matrix.mulVec_mulVec,show G * restrictor n d F = _ from h,← Matrix.mulVec_mulVec]
    simp [restrictor,Matrix.mulVec_diagonal,b]
  rw [c,sway,rectangle_in _ a b]
  obtain ⟨j,y,t⟩ := p i
  have v : G i = (op i.val).2.1 • axis F i + (op i.val).2.2 • axis F j := funext t
  rw [Matrix.mulVec,show G i = _ from v,add_dotProduct,smul_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,y]
  simp only [trim,ite_eq_left b,smul_eq_mul]

theorem full (x : Fin n → F) (g : Mem F) (v : View n g x) : data n g = x :=
  funext fun i => v i i.isLt

def pass (m d : ℕ) (op : Sparse.Diagonal F) (y z : Log.Book F) (X : Grid F) : Grid F :=
  Log.act m true z (sway m d op (Log.undo m true y X))

structure Middle (d : ℕ) (op : Sparse.Diagonal F) (z : Ledger F)
    (V₁ V₂ G : Matrix (Fin n) (Fin n) F) : Prop where
  before : Traces d V₁ z.1
  after : Traces d V₂ z.2
  old : IsUnit V₁
  new : IsUnit V₂
  lines : ∀ i, Line op G i
  block : Block d G

def center (V₁ V₂ G : Matrix (Fin n) (Fin n) F) := V₂⁻¹ * G * V₁

theorem Middle.short (h : Middle d op z V₁ V₂ G) (a : k < m) (w : View d (X k) x) :
    View d (pass m d op z.1.2 z.2.2 X k) (center V₁ V₂ G *ᵥ x) := by
  have v := from_trim (of_lifted h.before.partialEq) w (h.before.undo_rows h.old X true a)
  have s := line_trim h.block h.lines a v
  rw [center,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact from_trim ((of_lifted h.after.partialEq).inv h.new) s
    (h.after.act_rows h.new _ true a)

theorem Middle.long (h : Middle d op z V₁ V₂ G) (a : k < m) (w : View n (X k) x) :
    View n (pass m n op z.1.1 z.2.1 X k) (center V₁ V₂ G *ᵥ x) := by
  have u := h.before.undo h.old X true a
  rw [full x _ w] at u
  have v : View n (Log.undo m true z.1.1 X k) (V₁ *ᵥ x) := fun i _ => congrFun u i
  have s := line_trim (separated (G:=G) (d:=n) (fun i j _ => iff_of_true i.isLt j.isLt)) h.lines a v
  have f := h.after.act h.new (sway m n op (Log.undo m true z.1.1 X)) true a
  rw [full _ _ s] at f
  rw [center,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact fun i _ => congrFun f i

end NR15.Transmit
