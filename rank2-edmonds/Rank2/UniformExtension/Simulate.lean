import Rank2.UniformExtension.Ground

/-! The source takes the grid and the ordinary input vector separately.
It returns an ordinal and a vector of flags. This allows all entries of
a rectangular compressed input to be supplied in a fixed linear order. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

variable {d a m C w : ℕ} {K L : Type} [Field K] [Field L]
    [DecidableEq K] [DecidableEq L]

abbrev Report (m : ℕ) := Shape.pair .index (.arr m .flag)
abbrev Source (d a m : ℕ) :=
  Emit (.pair (VectorIn d) (VectorIn a)) (Report m)

def play (P : Source d a m) (z : Vector K d) (x : Vector K a) :=
  P.tape.exec (fun _ => 0) (z,x)

def special (P : Source d a m) (z : Cells d (width d) K) (x : Vector K a) :
    Meter (ℕ × Vector Bool m) :=
  let n := widthRun d
  let b := primeInput n.val x
  let r := run n.val K P.tape (z,b.val.2) b.val.1
  ⟨r.val.2,n.work+b.work+16+P.work+r.work⟩

def direct (P : Source d a m) (x : Vector K a) : Meter (ℕ × Vector Bool m) :=
  let b := launch K d
  match b.val with
  | .basic z =>
    let r := play P z x
    ⟨r.val,b.work+16+65*P.work+r.work⟩
  | .tower z =>
    let r := special P z x
    ⟨r.val,b.work+16+r.work⟩

omit [DecidableEq K] [DecidableEq L] in
theorem report_eq {n : ℕ} {s : Spectrum n K L} {i : Fin n}
    {x y : ℕ × Vector Bool m} (h : Linked s i (Report m) x y) : x = y := by
  refine Prod.ext h.1 ?_
  ext j hj
  exact h.2 ⟨j,hj⟩

def specialTime (d a v c w : ℕ) :=
  64*(d+1) + initTime (width d) a + 16 + 65*v + c*w

theorem special_ok [IsAlgClosed L] (f : K →+* L)
    (P : Source d a m) (x : Vector K a) {z : Cells d (width d) K} (hz : Covers z)
    (hc : ∀ s : Spectrum (width d) K L,
      Extension.Correct s w (panels (width d)).gates) :
    ∃ y : Vector L d, Function.Injective y.get ∧
      let t := play P y (x.map f)
      (special P z x).val = t.val ∧
      (special P z x).work ≤ specialTime d a P.work (tariff (width d) w) t.work := by
  obtain ⟨s,u,hg,hi,hu⟩ := hz L f
  let b := primeInput (width d) x
  let y := fun i => Vector.ofFn (u i)
  have hy (i : Fin (width d)) (j : Fin d) : (y i).get j = u i j := by
    simp [y,Vector.get]
    rfl
  have hn : 0 < width d := degree_pos _
  let _ : Nonempty (Fin (width d)) := ⟨⟨0,hn⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := initialized hn x
  have hv : s.Valid (graph b.val.1) := by rw [show graph b.val.1 = 1 from h₁]; exact s.valid_one
  have ha : Follows s b.val.1 (.pair (VectorIn d) (VectorIn a))
      (z,b.val.2) (fun i => (y i,x.map f)) := by
    intro i _
    constructor
    · intro j
      change s.See i (graph (z.get j)) ((y i).get j)
      rw [hy]
      exact hu i j
    · intro j
      change s.See i (graph ((primeInput (width d) x).val.2.get j)) ((x.map f).get j)
      rw [h₂]
      simpa [Vector.get] using hg (x.get j) i
  obtain ⟨i,_,hr,hw⟩ := execute (hc s) P hv ha
  refine ⟨y i,fun j k he => hi i (by rw [←hy,←hy]; exact he),report_eq hr,?_⟩
  unfold special specialTime
  dsimp only
  rw [add_assoc _ P.work,add_assoc _ (65*P.work)]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (widthRun_work d) h₃) _) hw

end Rank2.UniformExtension.Virtual
