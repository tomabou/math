import NR53.ReachKeep
import NR53.ReachPaid

/-! Format shared by the first column product, the numerical schedule, and the second traversal. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

structure Archive (F I : Type) [Field F] where
  packet : Replace.Packet F
  axes : I ≃ Fin packet.2.1.1

namespace Archive
variable (κ : Archive F I)

abbrev count := κ.packet.1
abbrev width := κ.packet.2.1.1
abbrev flags := κ.packet.2.1.2
abbrev zone (o : ℕ) (i : I) := (κ.flags o).2.2.2.2 (κ.axes i).val = true
def col (o : ℕ) := Replace.read κ.axes (Replace.rows κ.packet o)

structure Known (o : ℕ) (L : Set I) (_π p _s : I → ℤ) (l : ℤ) (j : I)
    (v : I → F) (_U : Op) : Prop where
  valid : o < κ.count
  area : ∀ i, κ.zone o i ↔ i ∈ L
  time : (κ.flags o).2.2.2.1 = l
  base : (κ.flags o).2.2.1 = p j
  pin : (κ.flags o).1 = (κ.axes j).val
  row : κ.col o = v

def product (o : ℕ) := Replace.seq true (Replace.oldRule κ.packet.2.1)
  (Replace.rows κ.packet) o

def Shows (o : ℕ) (B : Op) :=
  ∃ M : (I → F) ≃ₗ[F] (I → F), M.toLinearMap = mat B ∧
     Replace.Realizes κ.axes (κ.product o) M

theorem first : κ.Shows 0 (LinearEquiv.refl F D) := by
  refine ⟨LinearEquiv.refl F (I → F),?_,Replace.Realizes.id _⟩
  apply LinearMap.ext
  intro x
  change x = (vac (1:D))⁻¹ • firstVec (gen F x)
  rw [map_one,inv_one,one_smul,first_atom]

def answer [DecidableEq F] := Replace.solve true κ.packet
def past [DecidableEq F] (o : ℕ) := Replace.read κ.axes (κ.answer.2.2 o)
end Archive

variable {κ : Archive F I} [DecidableEq F]

theorem Archive.Known.compute
    (req : κ.Known o L π p s l j v (A₀.trans (liftAt A j v h)))
    (g : Spin A₀) (w : Confined A₀ L) (co : Confined C₀ J) (pre : Spin C₀)
    (dis : Disjoint J L) (sh : κ.Shows o (C₀.trans A₀))
    (off : Remote (liftAt A j v h) L) (held : j ∈ L) :
    κ.Shows (o+1) (C₀.trans (A₀.trans (liftAt A j v h))) ∧
    ∀ i, κ.past o i = tipForm (A₀.trans (liftAt A j v h)) j (axis F i) := by
  obtain ⟨M,f,d⟩ := sh
  have v₀ : κ.col o j = 1 := by rw [req.row,h]
  obtain ⟨real,col⟩ := Replace.previous (m:=κ.flags) (Replace.output_ok true κ.packet)
    req.valid d req.pin v₀
  refine ⟨⟨M.trans (shear j (κ.col o) v₀),?_,real⟩,fun i => ?_⟩
  · change (shear j (κ.col o) v₀).toLinearMap.comp M.toLinearMap =
      mat ((C₀.trans A₀).trans (liftAt _ _ _ _))
    rw [f,unit_mat (pre.chain g) (by rw [LinearEquiv.trans_apply,co.one,w.one]),
      lift_mat]
    exact congrArg (fun v => (rebase j v).comp (mat (C₀.trans A₀))) req.row
  · have e : M (axis F i) = mat A₀ (mat C₀ (axis F i)) := by
      change M.toLinearMap _ = _
      rw [f,unit_mat pre co.one];rfl
    refine (col i).trans ?_
    change rebase j (κ.col o) (M (axis F i)) j =
      mat (A₀.trans (liftAt A j v h)) (axis F i) j
    rw [e,req.row,unit_mat g w.one,LinearMap.comp_apply,← ahead co dis w g off held i,
      lift_mat]
    rfl

end Spin

end NR53.Wedge
