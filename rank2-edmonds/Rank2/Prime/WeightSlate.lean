import Rank2.Prime.WeightExpr

/-! Constructing all three binary filters at constant cost per entry. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}

abbrev Slate (d m : ℕ) := Both (WeightInput d m) (Both (AddrV m) (Track m))

def slate (z : Fin d → K) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) : Slate d m K :=
  ((z,W),v,p)

def grid (d m : ℕ) : Code (Slate d m) (Point d) := .seq .fst .fst
def cells (d m : ℕ) : Code (Slate d m) (TableW m) := .seq .fst .snd
def pivot (d m : ℕ) : SelectV (Slate d m) m := .seq .snd .fst
def rep (d m : ℕ) : Code (Slate d m) (Track m) := .seq .snd .snd

def tariff := 4096

structure Small (g : Gauge K) (h : ℕ) (z : Fin d → K) (W : Cells m K) : Prop where
  alphabet : Stage.Alphabet g h z
  data : Low g h (TableW m) W

omit [DecidableEq K] in
theorem Small.low (h₀ : Small g h z W) (v : Fin m) (p : Fin m → Fin m) :
    Low g h (Slate d m) (slate z W v p) :=
  ⟨⟨h₀.alphabet.2,h₀.data⟩,trivial,fun _ => trivial⟩

namespace Gate

def lhsF (d : ℕ) (q : Gate) (i j : Fin m) : Code (Slate d m) Flag :=
  let e := edge (cells d m)
  let n := Atomic.far (cells d m)
  let v := pivot d m
  match q with
  | .twins => both (e (.addr i) v) (e (.addr i) (.addr j))
  | .near => both (e (.addr j) v) (both (e (.addr i) v) (e (.addr j) (.addr i)))
  | _ => both (e (.addr i) v) (both (n (.addr j) v) (n (.addr i) (.addr j)))

def midF (d : ℕ) (q : Gate) (i j : Fin m) : Code (Slate d m) Flag :=
  let e := edge (cells d m)
  let n := Atomic.far (cells d m)
  let v := pivot d m
  match q with
  | .twins => both (e (.addr j) v) (e (.addr j) (.addr i))
  | .near => both (n (.addr j) v) (n (.addr i) (.addr j))
  | .far => both (n (.addr j) v) (e (.addr i) (.addr j))
  | _ => e (.addr i) (.addr j)

def rhsF (d : ℕ) (q : Gate) (i j : Fin m) : Code (Slate d m) Flag :=
  let e := edge (cells d m)
  let n := Atomic.far (cells d m)
  match q with
  | .twins => n (.addr i) (.addr j)
  | .near => e (.addr j) (.addr i)
  | _ => e (.addr i) (.addr j)

open Rank2.Prime.Weight.Expr

def sourceF (d : ℕ) (q : Gate) (r : Rule) (i j : Fin m) : Code (Slate d m) Scalar :=
  let f := normX (cells d m) r (pivot d m)
  match q with
  | .twins => f (.addr j) (.addr i)
  | .near | .far => f (.addr i) (.addr j)
  | .side => alphaF (cells d m) (pivot d m) (.addr i) (.addr j)
  | .shift => betaF (cells d m) (pivot d m) (.addr i) (.addr j)

def targetF (d : ℕ) (q : Gate) (r : Rule) (i j : Fin m) : Code (Slate d m) Scalar :=
  let f := normX (cells d m) r (pivot d m)
  match q with
  | .twins => f (.addr i) (.addr j)
  | .near => diffF r (f (.addr i) (.addr j)) (f (pivot d m) (.addr j))
  | .far => diffF r (diffF r (stepF r) (f (pivot d m) (.addr j))) (f (.addr j) (.addr i))
  | .side => alphaQ (cells d m) (pivot d m) (.addr i) (.addr j) (rep d m)
  | .shift => betaQ (cells d m) (pivot d m) (.addr i) (.addr j) (rep d m)

variable (h₀ : Small g h z W)
include h₀

theorem lhs_ok :
    Rules g (q.lhsF d) (slate z W v p) (q.lhs W v) tariff (roof tariff h) := by
  intro i j
  apply test (h₀.low v p)
  · cases q <;> simp only [lhsF,edge,Atomic.far,cells,pivot,ne,both,opposite,Bridge.Scene.same,getH,box,
      Code.get,Code.atIdx,cap,tariff] <;> decide
  cases q <;> dsimp only [lhsF,lhs] <;>
    repeat' first | rw [val_both] | rw [edge_iff] | rw [far_iff]
  all_goals rfl

theorem mid_ok :
    Rules g (q.midF d) (slate z W v p) (q.mid W v) tariff (roof tariff h) := by
  intro i j
  apply test (h₀.low v p)
  · cases q <;> simp only [midF,edge,Atomic.far,cells,pivot,ne,both,opposite,Bridge.Scene.same,getH,box,
      Code.get,Code.atIdx,cap,tariff] <;> decide
  cases q <;> dsimp only [midF,mid] <;>
    repeat' first | rw [val_both] | rw [edge_iff] | rw [far_iff]
  all_goals rfl

theorem rhs_ok :
    Rules g (q.rhsF d) (slate z W v p) (q.rhs W) tariff (roof tariff h) := by
  intro i j
  apply test (h₀.low v p)
  · cases q <;> simp only [rhsF,edge,Atomic.far,cells,ne,both,opposite,Bridge.Scene.same,getH,box,
      Code.get,Code.atIdx,cap,tariff] <;> decide
  cases q <;> dsimp only [rhsF,rhs] <;> first | rw [edge_iff] | rw [far_iff]
  all_goals rfl

end Gate

end Weight

end Rank2.Prime
