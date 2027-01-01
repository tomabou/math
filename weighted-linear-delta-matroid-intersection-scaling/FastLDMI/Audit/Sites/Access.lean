import FastLDMI.Audit.Sites.Member
import FastLDMI.Audit.Sites.Live

/-!
Only two implementations of a point test are needed. The parent has
either a dense mask already supplied by the enclosing loop, or the
sparse dictionary attached to a generated site. One length read for the
sparse case is hoisted out of the traversal. The dense case passes the
address, reads the bit and returns it. In both cases four steps suffice.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

inductive Mask (V : Type)
  | dense (cells : V → Bool)
  | keyed (keys : Sparse.Entries V)

def Mask.ask (M : Mask V) (i : V) : Measured Bool :=
  match M with
  | .dense cells => ⟨cells i,steps [.read,.read,.write,.jump]⟩
  | .keyed e => quick e i

def Mask.Shows (M : Mask V) (s : Finset V) := ∀ i, M.ask i = ⟨decide (i ∈ s),4⟩

theorem Indexed.shows {e : Sparse.Entries V} (v : Indexed e) :
    Mask.Shows (.keyed e) e.rows.toFinset := v.quick_at

theorem dense_shows {cells : V → Bool} (v : ∀ i, cells i = true ↔ i ∈ s) :
    Mask.Shows (.dense cells) s := by
  intro i
  exact congrArg₂ Measured.mk (Bool.eq_iff_iff.mpr (by simpa using v i)) rfl

def blocked (M : Mask V) (bit : V → Bool) (u : V → V) (i : V) : Measured Bool :=
  let y := M.ask i
  let j := u i
  let z := M.ask j
  ⟨y.result && bit i && z.result,y.time+z.time+steps [.read,.read,.jump,.jump]⟩

variable {M T : Mask V} {D : Finset V} {bit : V → Bool} {u : V → V}

theorem blocked_exact (u : V → V) (i : V) (a : M.Shows s)
    (b : ∀ i, bit i = true ↔ i ∈ D) :
    blocked M bit u i = ⟨decide (i ∈ Arms.TJ.erased D u s),12⟩ := by
  rw [blocked,a i,a (u i)]
  apply congrArg₂ Measured.mk _ rfl
  apply Bool.eq_iff_iff.mpr
  simp [b,Arms.TJ.erased,and_assoc]

def strike (M T : Mask V) (bit : V → Bool) (u : V → V)
    (o : Arms.TJ.Extended.Reply V K) (a : ℕ) : List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i :: l =>
    let j := u i
    let p := M.ask i
    let q := M.ask j
    let r := T.ask j
    let take := p.result && bit i && q.result && !r.result && decide (i ≠ o.pivot) &&
      decide (o.label i = some a)
    let w := strike M T bit u o a l
    ⟨take || w.result,w.time+p.time+q.time+r.time+
      steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.jump,.write]⟩

omit [Field K] in
theorem strike_exact {X : Bundle V K} (u : V → V) (a : ℕ) (l : List V)
    (e : M.Shows s) (f : T.Shows X.block.zone) (b : ∀ i, bit i = true ↔ i ∈ D) :
    strike M T bit u X.o a l = strikes s D u X a l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [strike,e i,e (u i),f (u i),ih,strikes]
    apply congrArg₂ Measured.mk _ rfl
    apply Bool.eq_iff_iff.mpr
    simp [b,and_assoc]

end FastLDMI.Audit.Sites
