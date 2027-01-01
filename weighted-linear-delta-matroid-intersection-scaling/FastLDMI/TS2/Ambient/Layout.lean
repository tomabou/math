import FastLDMI.TS2.Physical.State
import FastLDMI.Global.Slate.Map

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ambient

open Small Isle Pulse Compress
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {A : Type} {n : ℕ} {m : V → V} {e : U → V} {l : List V}

/-- A public numbering of the finite keys. The caller supplies and
consumes arrays in this order. No choice of order depends on the data. -/
structure Layout (V : Type) [Fintype V] where
  pos : V ≃ Fin (Fintype.card V)

def layout (V : Type) [Fintype V] : Layout V := ⟨Fintype.equivFin V⟩
def Layout.len (_ : Layout V) := Fintype.card V
theorem length_eq (v : Layout V) : v.len = Fintype.card V := rfl

def equal (v : Layout V) (i j : V) :=
  Pulse.equal (Strip.fin (Fintype.card V)) (v.pos i) (v.pos j)

theorem equal_val (v : Layout V) (i j : V) :
    (equal v i j).val = decide (i = j) := by simp [equal,Pulse.equal]

/-- Bit-mask view at public addresses. Its only observation is a single
bit lookup at the corresponding address. -/
def Layout.bits (v : Layout V) (s : Finset (Fin (Fintype.card V))) :=
  s.map v.pos.symm.toEmbedding

theorem bit_at (v : Layout V) (s : Finset (Fin (Fintype.card V))) (i : V) :
    i ∈ v.bits s ↔ v.pos i ∈ s := by
  simp [Layout.bits,mem_map,Equiv.symm_apply_eq]

def loop (v : Layout V) (p : V → Pulse A) (j : Fin (Fintype.card V)) := do
  let i ← Pulse.read (⇑v.pos.symm) j
  p i

theorem loop_le (v : Layout V) {p : V → Pulse A} (h : ∀ i, (p i).time ≤ n)
    (j : Fin (Fintype.card V)) : (loop v p j).time ≤ 4+n :=
  Nat.add_le_add_left (h _) _

def mask (v : Layout V) (p : V → Pulse Bool) := do
  let b ← Pulse.mask (Strip.fin (Fintype.card V)) (loop v p)
  ref (v.bits b)

theorem mask_val (v : Layout V) (p : V → Pulse Bool) (i : V) :
    i ∈ (mask v p).val ↔ (p i).val = true := by
  simp [mask,bit_at,Pulse.mask_val,Axis.mem_bits,loop,Pulse.read]

theorem mask_le (v : Layout V) {p : V → Pulse Bool} (h : ∀ i, (p i).time ≤ n) :
    (mask v p).time ≤ 6+v.len*(n+8) := by
  have s := Pulse.mask_le (Strip.fin (Fintype.card V)) (loop_le v h)
  rw [Strip.fin_len] at s
  simp only [mask,bind_time,ref_time,length_eq]
  linarith

def fill (v : Layout V) (p : V → Pulse A) := do
  let b ← tab (Strip.fin (Fintype.card V)) (loop v p)
  ref (b ∘ v.pos)

theorem fill_val (v : Layout V) (p : V → Pulse A) :
    (fill v p).val = fun i => (p i).val := by
  ext i
  simp [fill,tab_val,loop,Pulse.read]

theorem fill_le (v : Layout V) {p : V → Pulse A} (h : ∀ i, (p i).time ≤ n) :
    (fill v p).time ≤ 6+v.len*(n+8) := by
  have s := tab_le (Strip.fin (Fintype.card V)) (loop_le v h)
  rw [Strip.fin_len] at s
  simp only [fill,bind_time,ref_time,length_eq]
  linarith

end Ambient

end
end FastLDMI.TS2
