import GMP.Panels.Direction.Motion
import GMP.Panels.KeyApart

/-! A current contact below the deadline vanishes across distinct blocks.
The raw contact with an untouched label is preserved at every earlier level. -/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



theorem mirror {K : Matrix (Node n m) (Node n m) Bit} (symm : ∀ x y, K x y = K y x)
    (C E : SignalSpace n m) : C ⬝ᵥ K *ᵥ E = E ⬝ᵥ K *ᵥ C := by
  rw [Matrix.dotProduct_mulVec,dotProduct_comm]
  have t : C ᵥ* K = K *ᵥ C := by
    funext i
    rw [Matrix.vecMul,Matrix.mulVec,dotProduct_comm]
    exact congrArg (· ⬝ᵥ C) (funext fun x => symm x i)
  rw [t]

theorem flatten (h : FrozenChart G s t k a) (C E : SignalSpace n m) :
    h.coefficients C ⬝ᵥ E = ∑ x, C x * (glyph (h.code x) ⬝ᵥ E) := by
  simp only [coefficients,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem contact_zero (sep : t.block x ≠ t.block y)
    (lt : h.level x + h.level y < 2*k+1) :
    glyph (h.code x) ⬝ᵥ h.K0 *ᵥ glyph (h.code y) = 0 := by
  have nil : h.distant x y = 0 := not_not.mp fun nz => lt.not_ge (h.distant_level nz)
  rw [distant,ite_eq_left sep,h.spoke_sound sep] at nil
  rw [Matrix.dotProduct_mulVec]
  exact nil

theorem same_block_zero (lib : Valid h L) (sep : t.block x ≠ t.block y) :
    glyph (h.code x) ⬝ᵥ glyph (h.code y) = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_contra nz
  exact sep ((h.glyph_block lib (glyph_uses (left_ne_zero_of_mul nz))).trans
    (h.glyph_block lib (glyph_uses (right_ne_zero_of_mul nz))).symm)

def UntouchedBlock (D : h.Bag) (x : Node n m) :=
  ∀ y ∈ D.U, t.block x ≠ t.block y

theorem price_drop (lib : Valid h L) (idle : D.UntouchedBlock x)
    (lt : h.level x + h.age c < 2*k+1)
    (rows : Combination (fun E => ∃ y, B.Deposited D c y ∧ E = glyph (h.code y)) C) :
    glyph (h.code x) ⬝ᵥ C = 0 ∧ glyph (h.code x) ⬝ᵥ h.K0 *ᵥ C = 0 := by
  induction rows with
  | zero => simp
  | term hit =>
    obtain ⟨y,q,rfl⟩ := hit
    obtain ⟨z,mz,e⟩ := q.active
    have sep : t.block x ≠ t.block y := fun f => idle z mz (f.trans e)
    exact ⟨same_block_zero lib sep,contact_zero sep ((Nat.add_le_add_left q.small _).trans_lt lt)⟩
  | plus _ _ l r =>
    rw [Matrix.mulVec_add,dotProduct_add,dotProduct_add,l.1,l.2,r.1,r.2,add_zero]
    exact ⟨rfl,rfl⟩

theorem current_raw (lib : Valid h L) (idle : D.UntouchedBlock x)
    (f : D.AtRest c) (lt : h.level x + h.age c < 2*k+1) :
    glyph (h.code x) ⬝ᵥ D.current *ᵥ h.stencil c =
      glyph (h.code x) ⬝ᵥ h.K0 *ᵥ h.stencil c := by
  obtain ⟨C,rows,e⟩ := transfer_base lib f
  obtain ⟨l,r⟩ := price_drop lib idle lt rows
  have dot := congrArg (glyph (h.code x) ⬝ᵥ ·) e
  simp only [Matrix.mulVec_add,dotProduct_add,l,r,add_zero] at dot
  exact (add_left_cancel dot).symm

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



def Shielded (D : h.Bag) (x : Node n m) :=
  D.UntouchedBlock x ∨ h.major x ∧ h.ExteriorPosition x

theorem Shielded.clean (ok : D.Shielded x) {E : h.Bag}
    (old : E.Deposited D c y) (opp : (config G.matrix s).base x ≠ h.polarity c) :
    t.block x ≠ t.block y := by
  intro eq
  rcases ok with l|⟨major,ext⟩
  · obtain ⟨z,mz,same⟩ := old.active
    exact l _ mz (eq.trans same)
  have ne := fun e => opp (Eq.trans e old.side)
  exact ne (congrArg _ (separate_real major ext ne eq))

theorem current_preserved (lib : Valid h L) (guard : D.Shielded x)
    (f : D.AtRest c) (opp : (config G.matrix s).base x ≠ h.polarity c)
    (lt : h.level x + h.age c < 2*k+1) :
    glyph (h.code x) ⬝ᵥ D.current *ᵥ h.stencil c =
      glyph (h.code x) ⬝ᵥ h.K0 *ᵥ h.stencil c := by
  obtain ⟨C,rows,e⟩ := transfer_base lib f
  have nil : glyph (h.code x) ⬝ᵥ C = 0 ∧ glyph (h.code x) ⬝ᵥ h.K0 *ᵥ C = 0 := by
    clear e
    induction rows with
    | zero => simp
    | term hit =>
      obtain ⟨y,q,rfl⟩ := hit
      have sep := guard.clean q opp
      exact ⟨same_block_zero lib sep,contact_zero sep ((Nat.add_le_add_left q.small _).trans_lt lt)⟩
    | plus _ _ l r =>
      simp only [Matrix.mulVec_add,dotProduct_add,l.1,l.2,r.1,r.2,add_zero,and_self]
  have dot := congrArg (glyph (h.code x) ⬝ᵥ ·) e
  simp only [Matrix.mulVec_add,dotProduct_add,nil.1,nil.2,add_zero] at dot
  exact (add_left_cancel dot).symm

theorem raw_low (sep : ∀ y, h.ordinarySignal c y ≠ 0 → t.block x ≠ t.block y)
    (lt : h.level x + h.age c < 2*k+1) :
    glyph (h.code x) ⬝ᵥ h.K0 *ᵥ h.stencil c = 0 := by
  rw [mirror h.K0_symm,stencil,flatten]
  refine sum_eq_zero fun y _ => ?_
  by_cases a : h.ordinarySignal c y = 0
  · rw [a,zero_mul]
  rw [mirror h.K0_symm,contact_zero (sep y a) (by rw [(h.ordinary_data a).1]; exact lt),mul_zero]

theorem physical_price (lib : Valid h L)
    (guard : ∀ x, h.ordinarySignal c₁ x ≠ 0 → D.Shielded x)
    (opp : h.polarity c₁ ≠ h.polarity c₂)
    (sep : ∀ x y, h.ordinarySignal c₁ x ≠ 0 → h.ordinarySignal c₂ y ≠ 0 → t.block x ≠ t.block y)
    (f : D.AtRest c₂) (lt : h.age c₁ + h.age c₂ < 2*k+1) :
    h.stencil c₁ ⬝ᵥ D.current *ᵥ h.stencil c₂ = 0 := by
  rw [stencil,flatten]
  refine sum_eq_zero fun x _ => ?_
  by_cases a : h.ordinarySignal c₁ x = 0
  · rw [a,zero_mul]
  obtain ⟨age,side⟩ := h.ordinary_data a
  have cost : h.level x + h.age c₂ < 2*k+1 := by rwa [age]
  rw [current_preserved lib (guard x a) f (by rwa [side]) cost,
      raw_low (fun y b => sep x y a b) cost,mul_zero]

end GMP.Panels.FrozenChart.Bag
