import NR53.PulseMask
import NR53.PulseSites

/-! Two positive velocities cannot meet on the tight table after a positive interval. Thus the potentially quadratic term of every simultaneous shear vanishes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse
open EchoCheck Wires

section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}

section
variable (d : OnRoot R y) (s : Speeds w b) (r : Arrives b (startHubs R y))

include d s r

omit s r in
theorem separated (p : rising y w) (i j : Fin n) (l : 0 < (w i.val).2 + (w j.val).2) :
    (trimmed D y.1.2).B i j = 0 := by
  rw [trim_at,← d.data.mat,edge]
  split
  next u =>
    split
    next a =>
      by_contra h
      have := p _ a _ (j.isLt.trans_eq d.data.length.symm) h (by omega)
      omega
    next a =>
      split
      next c =>
        rw [sub_eq_zero]
        by_contra h
        have := p _ c _ (i.isLt.trans_eq d.data.length.symm) (Ne.symm h) l
        omega
      · rfl
  · rfl

omit d s r in
theorem up_pin (z : b.level i = 2) : rate b (b.pin i) = 1 := by
  simp [rate,b.common,z,b.fixed]

theorem mixed (p : rising y w) (h : Allowed y b f) (i j : Fin n) :
    f j * (f i * (trimmed D y.1.2).B (b.pin j) (b.pin i)) = 0 := by
  by_cases a : f j = 0
  · simp [a]
  by_cases t : f i = 0
  · simp [t]
  have k := separated d p (b.pin j) (b.pin i) (by
    rw [s.vel,s.vel,up_pin (h j a).1,up_pin (h i t).1];decide)
  simp [k]

omit d s r in
theorem expand (B : Matrix (Fin n) (Fin n) F) (b : Stage (Fin n)) (f : Fin n → F)
    (j i : Fin n) :
    Echo.line b f j ⬝ᵥ B *ᵥ Echo.line b f i =
    B j i - f i * B j (b.pin i) - f j * (B (b.pin j) i - f i * B (b.pin j) (b.pin i)) := by
  rw [dotProduct_comm,vanishes]
  change B j ⬝ᵥ _ - f j * (B (b.pin j) ⬝ᵥ _) = _
  rw [vanishes,vanishes]

theorem linear (p : rising y w) (h : Allowed y b f) (j i : Fin n) :
    Echo.line b f j ⬝ᵥ (trimmed D y.1.2).B *ᵥ Echo.line b f i = 0 ↔
    (trimmed D y.1.2).B j (b.pin i) * f i + (trimmed D y.1.2).B (b.pin j) i * f j =
      (trimmed D y.1.2).B j i := by
  rw [expand,mul_sub,mixed d s r p h,sub_zero,sub_sub,sub_eq_zero,
    mul_comm (f i),mul_comm (f j),eq_comm]

end

/-! Scalar equations for the mask, source, and one crossing pair. A zero row denotes a vacuous condition. -/
section

def source (y : Drive F) (w : Motion) (i : ℕ) : Eqn F :=
  if (w i).2 < 1 then ((i,lightSource y (y.1.1.2.1 i)),(i,0),lightSource y i)
  else ((i,0),(i,0),0)

def equalEdge (y : Drive F) (j i : ℕ) :=
  if y.1.2 j + y.1.2 i = 0 then edge y.1.1 j i else 0

def contactEq (y : Drive F) (w : Motion) (j i : ℕ) : Eqn F :=
  let pin := y.1.1.2.1
  if (w j).2 + (w i).2 < 0 ∧ pin j ≠ pin i then
    ((i,equalEdge y j (pin i)),(j,equalEdge y (pin j) i),equalEdge y j i)
  else ((i,0),(j,0),0)

def coeffs (n : ℕ) (u : Mem F) := fun i : Fin n => u i.val

variable (d : OnRoot R y) (s : Speeds w b) (r : Arrives b (startHubs R y))
include d s r

omit s r in
theorem equal_at (j i : Fin n) :
    equalEdge y j.val i.val = (trimmed D y.1.2).B j i := by
  rw [equalEdge,d.data.mat,trim_at]

omit s r in
theorem source_at (i : Fin n) : lightSource y i.val = eqRow D y i := by
  rw [lightSource,eqRow,d.data.input]

theorem source_ok (i : Fin n) :
    Holds u (source y w i.val) ↔
      (loose b i → eqRow D y ⬝ᵥ Echo.line b (coeffs n u) i = 0) := by
  rw [source,s.vel,← down,vanishes]
  split
  next p =>
    simp only [p,true_implies,Holds,hub_at d r,source_at d,zero_mul,add_zero,coeffs,
      sub_eq_zero]
    rw [mul_comm,eq_comm]
  next p => simp [Holds,p]

theorem pair_ok (o : rising y w) (h : Allowed y b (coeffs n u)) (j i : Fin n) :
    Holds u (contactEq y w j.val i.val) ↔
      (rate b j + rate b i < 0 → b.pin j ≠ b.pin i →
        Echo.line b (coeffs n u) j ⬝ᵥ (trimmed D y.1.2).B *ᵥ Echo.line b (coeffs n u) i = 0) := by
  simp only [contactEq,s.vel,hub_at d r,ne_eq,Fin.val_inj,linear d s r o h,← and_imp]
  split
  next p => simp [p,Holds,equal_at d,coeffs]
  next p => simp only [p,false_implies,Holds,zero_mul,add_zero]

end

/-! Two linear strips followed by the marked rows and columns. The universal specification works for both address validity and satisfaction. -/

theorem strip {Y : Type} {a l : ℕ} {f g : ℕ → Y} {p : Y → Prop} :
    (∀ k < a+l, p (if k < a then f k else g (k-a))) ↔
    (∀ k < a, p (f k)) ∧ (∀ k < l, p (g k)) := by
  rw [split_forall]
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left]
  exact and_congr_left fun _ => forall_congr' fun k => forall_congr' fun t => by rw [ite_eq_left t]

end

/-! Computations with a bounded number of reads and scalar operations for each selected address. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : X → Data F} {w : X → Motion} {i j : X → ℕ} {z : X → MapData F}
variable {y : X → Drive F} {q : X → Mem ℕ} {p : X → Sites}

theorem fixed_light (u : Fixed F y) (k : Fixed F i) :
    Fixed F (fun t => lightSource (y t) (i t)) :=
  .by_test ((u.snd.fst.plus (u.fst.snd.get k)).sameInt (.int 0))
    (u.fst.fst.snd.snd.snd.get k) (.lit 0)

end

end NR53.Front.Pulse
