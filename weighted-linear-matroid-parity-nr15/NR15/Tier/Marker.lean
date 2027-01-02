import NR15.Tier.Receipt
import NR15.Tier.ExtendPalette
/-! Store the sparse family and the edited coordinates. The numerical
representation gives constant-time access to each slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew NR53.Wedge NR53.Branched NR15.Root.Tags NR53.Front
open Finset Matrix NR15.Tier.Stream SignedTerminal Trim
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F) (y : Output)

abbrev Saved (F : Type) := (Mem Slip × Grid F × Grid F) × Index × Builder.Palette
abbrev slips (s : Saved F) := s.1.1
abbrev palette (s : Saved F) := s.2.2

def projected (x : Hand F) (k : ℕ) :=
  (board x).1.1.1.2 (root x) + (board x).1.1.1.2 (axisAt x k)

def query (x : Hand F) (s : Saved F) (i t : ℕ) :=
  let k := t-1
  if axisAt x k = root x then (0:F)
  else if rows x = 0 then (if i = 0 then 0 else 1)
  else if projected x k = (slips s i).2 then
    (if altered x k then s.1.2.2 (s.2.1.2.2 k) i else s.1.2.1 i t)
  else 0

def freshCenter (c : Ids) (v : Index) : Ids :=
  (c.1+v.1,tab 0 (c.1+v.1) (fun i => if i<c.1 then c.2 i else v.2.1 (i-c.1)+1))

def marked (x : Hand F) (t : ℕ) := altered x (t-1)
def update (x : Hand F) (n : ℕ) (c : Builder.Palette) (v : Index) : Builder.Palette :=
  (freshCenter c.1 v,clipped n (marked x) c.2.1,clipped n (marked x) c.2.2)

def save : Saved F :=
  ((ledger x y,pack x y,edit x y),changeList x,update x y.1 (colors x y) (changeList x))

theorem query_eq (p : 0 < rows x) (i : Fin y.1) (k : ℕ) :
    query x (save x y) i.val (k+1) =
      if axisAt x k = root x then 0 else
      if projected x k = toll x (labels (pairs x) y i) then edited x y i.val k else 0 := by
  simp only [query,Nat.add_sub_cancel,ite_eq_right p.ne',save,slips,ledger_toll,edited,keySlot]

variable {x y} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Selection (pairs x) → Channel F (Fin n)}
  {T : Selection (pairs x) → Option (Axis x) → F}

namespace Site
variable (h : Site x X ρ j f)
include h

theorem project (k : Axis x) :
    projected x (number x k).val =
      Wire.Reader.prices n X j + Wire.Reader.prices n X (f k) := by
  have w : board x = X := congrArg (fun v => v.2.1) h.view.file
  rw [projected,w,h.root,h.address];rfl

theorem recover_edit (b : Wire.Reader.Computed X ρ C u Y W)
    (q : Screen x j f (Wire.Reader.prices n X) a W raw)
    (t : Trials x j f (Wire.Reader.prices n X) Y W raw T)
    (p : Profile x (Y.submatrix f f) y) (i : Fin y.1) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Axis x, query x (save x y) i.val (spot x k) =
      c * response (coord F j) (raw (labels (pairs x) y i)) (f k) := by
  have l : ∀ V, Response F (check x (Y.submatrix f f) (column x) V) (T V) :=
    (h.column_eq b).symm ▸ t.line
  obtain ⟨c,v,e⟩ := h.edit_real b p l i
  refine ⟨c,v,fun k => ?_⟩
  let V := labels (pairs x) y i
  rw [spot,query_eq _ _ p.pos.pos,h.address,h.root]
  by_cases r : f k = j
  · rw [ite_eq_left (congrArg Fin.val r),not_ne_iff.mp (fun m => (q.free _ _ m).1 r),mul_zero]
  have z := congrFun (congrFun t.exact V) k
  change Origin.read j (raw V) (pin j f k) =
    (if direct j f (Wire.Reader.prices n X) k = toll x V then publish j f W (T V) k else 0) at z
  rw [direct,Function.comp_apply,pin,ite_eq_right r] at z
  change response (coord F j) (raw V) (f k) =
    (if Wire.Reader.prices n X j + Wire.Reader.prices n X (f k) = toll x V then
      (if f k = j then _ else decode f W (T V) (f k)) else 0) at z
  rw [ite_eq_right r] at z
  rw [ite_eq_right (mt Fin.ext r),h.project,e,z,mul_ite,mul_zero]

end Site
end NR15.Tier.Deal
