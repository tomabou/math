import FastLDMI.Execution.Listing.Leaf
import FastLDMI.Execution.Listing.Prefix
import FastLDMI.Execution.Listing.PageRecord
import FastLDMI.Execution.Listing.DemandRecord

/-! # Compiling each code constructor into instructions with input operands -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

def compile : {A B : Type} → Subcalls.Code A B → Body A B
  | _, _, .expr f => expr f
  | _, _, .decode f => decode f
  | _, _, .bind p k => bind p (compile (k p.val))
  | _, _, .growth w R D => Page.body w R D
  | _, _, .trials w d => Demand.body w d

theorem covers (c : Subcalls.Code A B) : Covers (compile c) c.run := by
  induction c with
  | expr f => exact cover_expr f
  | decode f => exact cover_decode f
  | bind p k ih => exact Covers.bind p (ih p.val)
  | growth w R D => exact Page.covers w R D
  | trials w d => exact Demand.covers w d

theorem exact {op : Task A B} (s : Translation op) (x : A) (y : B) (t : ℕ) :
    op x y t ↔ ∃ l, (compile s.code).run x y l ∧
      t = elapsed (project (compile s.code).act l) := by
  rw [s.correct]
  constructor
  · rintro ⟨k,h,e⟩
    obtain ⟨l,d,f⟩ := (covers s.code).backward h
    exact ⟨l,d,e.trans (congrArg elapsed f.symm)⟩
  · rintro ⟨l,d,f⟩
    exact ⟨_,(covers s.code).forward d,f⟩

end
end FastLDMI.Listing
