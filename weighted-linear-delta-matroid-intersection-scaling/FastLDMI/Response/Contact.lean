import FastLDMI.Response.Action

/-! # Reading a contact at the first common component -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ} {W : Zones k n} {T : Sweep.Tables K k n}

def origin (w : Path P D s) (Q : Input V K) (e : V ≃ Fin n) :=
  (Table.inBasis (first w) (-Q.mat)).submatrix e.symm e.symm

abbrev Tables (Q : Input V K) (w : Path P D s) (e : V ≃ Fin n) (o : Adapt.Output K k n)
    (W : Zones k n) (T : Sweep.Tables K k n) :=
  Sweep.Correct (Sweep.fans o.rho W) o.hub (limits e s) (origin w Q e) T

omit [Fintype V] [DecidableEq V] [Field K] in
theorem returned (e : V ≃ Fin n) (A : Matrix V V K) :
    (A.submatrix e.symm e.symm).submatrix e e = A := by ext; simp

namespace Plan
variable (a : Plan Q w e R o) (b : Tables Q w e o W T)
include a

theorem alt : Alt (origin w Q e) :=
  skew_sub (Table.inBasis_alt (alt_neg a.swap.new) _) _

include b

theorem current (h : t ≤ k) :
    (Sweep.current (origin w Q e) (Sweep.fans o.rho W) T.rows t).submatrix e e =
      Table.inBasis (basis w e o t) (-Q.mat) := by
  induction t with
  | zero => rw [Sweep.current_start]; exact returned e _
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    rw [Adapt.motion_change a.done a.alt b i,step w e o i,inBasis_mul,Table.inBasis,
      ← submatrix_mul_equiv _ _ _ e,← submatrix_mul_equiv _ _ _ e,← transpose_submatrix,
      ← inv_submatrix_equiv,fan_cast,ih (Nat.le_of_succ_le h)]

theorem get {i j : V} (a₁ : t ≤ k) (a₂ : (w.x t).m i ≠ (w.x t).m j)
    (a₃ : ∀ l : Fin k, l.val = t → i ∈ (s l).scope ∧ j ∈ (s l).scope) :
    T.contacts.submatrix e e i j = Table.inBasis (basis w e o t) (-Q.mat) i j := by
  have z := a.done.local (ordered w e) (a.answers.support a.swap e) W
  rw [submatrix_apply,b.get z (starts w e a₁ a₂ a₃),← a.current b a₁]; rfl

theorem read (i : Fin k) :
    Seen Q (w.x i) (basis w e o i) (T.contacts.submatrix e e) (fun j => j ∈ (s i).scope) := by
  intro j l u v m
  exact a.get b i.isLt.le m fun f x => (Fin.ext x : f = i).symm ▸ And.intro u v

theorem final : Seen Q (w.x k) (basis w e o k) (T.contacts.submatrix e e) All :=
  fun _ _ _ _ m => a.get b le_rfl m fun f x => (f.isLt.ne x).elim

def script : Replay.Script Q w (acts e o) (began w Q) (T.contacts.submatrix e e) where
  N := basis w e o
  q := prices w e o
  start := (leaves w a.swap).start
  base := by
    ext i
    change flipPrice (w.x 0).q D (e.symm (e i)) = flipPrice (w.x 0).q D i
    rw [Equiv.symm_apply_apply]
  price := a.price
  change := step _ _ _
  action := a.correct
  read := a.read b
  final := a.final b

end Plan
end
end FastLDMI.Response
