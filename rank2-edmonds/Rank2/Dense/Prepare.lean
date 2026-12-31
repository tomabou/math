import Rank2.Dense.Table

/-! A dense input is converted to the regular width-two interface.
The extra cost is linear in the dense input size and the three dimensions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

open Pencil
variable {g : Gauge K} {a : Buffers n p m K} {z : Bundle n p m K} {x : Data n p m K}

def pack (a : Buffers n p m K) (z : Bundle n p m K) : Data n p m K :=
  (a 0,fun k => (z k).1,fun k => (z k).2)

structure Represents (a : Buffers n p m K) (x : Data n p m K) : Prop where
  constant : x.1 = a 0
  coefficient : ∀ k : Fin m, Matrix.of (x.2.1 k) * Matrix.of (x.2.2 k) =
    Matrix.of (a k.succ)

theorem Proper.represents (hz : Proper g b a z) : Represents a (pack a z) :=
  ⟨rfl,fun k => (hz k).product⟩

theorem Proper.short (hz : Proper g (ceiling b) a z) (ha : Low g b a) :
    InputBound g (ceiling b) (pack a z) :=
  ⟨(ha 0).mono (by unfold ceiling;omega),fun i q => (hz q.1).lowU i q.2,
    fun q j => (hz q.1).lowV q.2 j⟩

theorem Represents.entry (hx : Represents a x) (k : Fin m) (i : Fin n) (j : Fin p) :
    Pencil.entry x k i j = a k.succ i j := by
  have h := congrArg (fun M : Block n p K => M i j) (hx.coefficient k)
  simpa only [Matrix.of_apply,Matrix.mul_apply,Pencil.entry] using h

theorem Represents.full (hx : Represents a x) :
    symbolic x (Support.all m) = symbol a := by
  ext i j
  simp [symbolic,symbol,Support.all,hx.entry,hx.constant]

theorem Represents.masked (hx : Represents a x) (s : Support m) :
    (symbol a).map (eraseVars s) = symbolic x s := by
  rw [← hx.full]
  exact symbolic_erase x (Support.le_all s)

theorem Represents.point (hx : Represents a x) (s : Support m) (t : Fin m → K) :
    atPoint x s t = Matrix.of (fun i j => a 0 i j +
      ∑ k : Fin m, if s k then t k * a k.succ i j else 0) := by
  ext i j
  simp only [atPoint,Matrix.of_apply,hx.entry,hx.constant]

def unzip (n p m : ℕ) : Code (Bundle n p m)
    (Both (Table (Fin m) (Rect n 2)) (Table (Fin m) (Rect 2 p))) :=
  .pair (.tab fun i => .seq (.atIdx .arg i) .fst)
    (.tab fun i => .seq (.atIdx .arg i) .snd)

def prepare (n p m : ℕ) : Code (Buffers n p m) (Data n p m) :=
  .pair (.atIdx .arg 0) (.seq (collect n p m) (unzip n p m))

def prepareW (n p m : ℕ) := 227*((m+1)*n*p) + 10*extent n p m

variable [DecidableEq K]

theorem unzip_ok (g : Gauge K) (z : Bundle n p m K) :
    Meets ((unzip n p m).run (height g) z) (fun i => (z i).1,fun i => (z i).2)
      (m*4 + m*4) 0 := by
  have hl (i : Fin m) : Meets ((.seq (.atIdx .arg i) .fst :
      Code (Bundle n p m) (Rect n 2)).run (height g) z) (z i).1 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr (i : Fin m) : Meets ((.seq (.atIdx .arg i) .snd :
      Code (Bundle n p m) (Rect 2 p)).run (height g) z) (z i).2 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  simpa only [unzip,Fintype.card_fin,max_self] using
    pair_meets (Code.tab_meets hl) (Code.tab_meets hr)

theorem prepare_ok (ha : Low g b a) (hp : Promise 2 a) :
    ∃ x : Data n p m K, Meets ((prepare n p m).run (height g) a) x (prepareW n p m)
      (ceiling b) ∧ Represents a x ∧ InputBound g (ceiling b) x := by
  obtain ⟨z,hw,hz⟩ := collect_ok ha hp
  have h₀ : Meets ((.atIdx .arg 0 : Code (Buffers n p m) (Rect n p)).run
      (height g) a) (a 0) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨pack a z,(pair_meets h₀ (seq_meets hw (unzip_ok g z))).weaken ?_ (by omega),
    hz.represents,hz.short ha⟩
  unfold collectW prepareW extent
  rw [Nat.succ_mul m n,Nat.add_mul _ _ p]
  omega

end Rank2.Audit.Dense
