import NR53.SheetData

/-! Decode arbitrary wire names as consecutive, row-first
labels, while keeping all scalar entries at their existing sites. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}
variable {Z : FieldBook F I E V} {s u : I → ℤ} {root : I → I}
  {f : Fin p × Bool ≃ I} {d : Fin h ≃ E}
namespace FieldBook

section

def turn (Z : FieldBook F I E V) (e : E) (b : Bool) :=
  if Z.side (Z.names.extra e false) = 1 then b else !b

def faceOrder (Z : FieldBook F I E V) (d : Fin h ≃ E) : Fin h × Bool ≃ E × Bool where
  toFun i := (d i.1,Z.turn (d i.1) i.2)
  invFun i := (d.symm i.1,Z.turn i.1 i.2)
  left_inv := by
    rintro ⟨i,b⟩
    simp only [Equiv.symm_apply_apply,turn]
    split <;> simp
  right_inv := by
    rintro ⟨e,b⟩
    simp only [Equiv.apply_symm_apply,turn]
    split <;> simp

def read (Z : FieldBook F I E V) (f : Fin p × Bool ≃ I) (d : Fin h ≃ E) : Table F p h V where
  names := (f.sumCongr (Z.faceOrder d)).trans Z.names
  fee := Z.fee
  side := Z.side
  mat := Z.mat
  cuts := ⟨Z.cuts.part ∘ d,Z.cuts.len ∘ d⟩

omit [Fintype I] [Fintype E] [Fintype V] [Field F] in
theorem read_keep (S : Set (Fin p × Bool)) :
    (Z.read f d).names.keep S = Z.names.keep (f '' S) := by
  ext x
  constructor
  · intro q i y
    exact ⟨f.symm i,q (f.symm i) (by change x = Z.names.first (f (f.symm i)); rw [f.apply_symm_apply,y]),
      f.apply_symm_apply i⟩
  intro q i y
  obtain ⟨k,v,t⟩ := q (f i) y
  exact f.injective t ▸ v

omit [Fintype I] [Fintype V] [Field F] in
theorem read_depth (x : V) : (Z.read f d).cuts.depth x = Z.cuts.depth x :=
  d.sum_comp (fun e => if x ∈ Z.cuts.part e then (Z.cuts.len e : ℤ) else 0)

omit [Fintype I] [Fintype V] [Field F] in
theorem read_dist (x y : V) : (Z.read f d).cuts.dist x y = Z.cuts.dist x y :=
  d.sum_comp (fun e => if (x ∈ Z.cuts.part e ↔ y ∈ Z.cuts.part e) then 0 else (Z.cuts.len e : ℤ))

end

end FieldBook

end NR53.Phys
