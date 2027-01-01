import FastLDMI.Blocking.Pipe.Scalar.RankBundle

/-! Prepare a principal pivot in factored form. All matrix accesses use the buffered aperture. The output also exposes the principal inverse and the two input panels for internal updates. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

structure Update (K : Type) (N k : ℕ) where
  inverse : Sq K k
  left : Rect K N k
  right : Rect K k N
  terms : List (RankOne (Fin N) (Fin N) K)

def action (s : MM.Seed) (x : Physical N K) (f : Fin k → Fin N) :
    Result (Update K N k) :=
  let p := x.fetchParts f
  let d := eliminate s p.value.1
  let e := thin s p.value.2.1 d.value.1
  let y := factors e.value p.value.2.2
  ⟨⟨d.value.1,e.value,p.value.2.2,y.value⟩,
    callWith 2+p.cost+fields 3+callWith 2+d.cost+fetch1+callWith 3+e.cost+
    callWith 2+y.cost+produce 4⟩

def build (x : Physical N K) (f : Fin k → Fin N) (g : Sq K k) : Update K N k :=
  ⟨g,x.leftAt f*g,x.rightAt f,bundle (x.leftAt f*g) (x.rightAt f)⟩

theorem action_value (h : MM.Schur.Good s) (v : 0 < k)
    (x : Physical N K) (f : Fin k → Fin N) :
    (action s x f).value = build x f (eliminate s (x.coreAt f)).value.1 := by
  simp only [action,fetchParts_eq,thin_eq h v,factors_value]
  rfl

def extend (x : Physical N K) (b : Update K N k) : Physical N K :=
  ⟨x.table.add b.terms,x.coeff⟩

theorem Represents.extend (h : x.Represents A) (v : x.Own f) (g : Sq K k) :
    (x.extend (build x f g)).Represents (correction A f g) := by
  unfold Represents correction
  rw [Matrix.add_mul]
  have y := h
  unfold Represents at y
  ext i j
  simp only [Physical.extend,Matrix.of_apply,Matrix.add_apply,Buffer.add_value,
    build,bundle_cell,h.left v,h.right,←y,Matrix.mul_assoc]

theorem Represents.inverse (h : x.Represents A) (v : x.Own f)
    (a : MM.Schur.Chosen mask₀ f) (y : MM.Schur.Good s) (d : Reg A (MM.Schur.mask mask₀)) :
    (eliminate s (x.coreAt f)).value.1 * x.coreAt f = 1 := by
  rw [h.core v]
  exact a.core_regular (eliminate_valid y _).inv d

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
