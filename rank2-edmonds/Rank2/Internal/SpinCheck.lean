import Rank2.Internal.Spin
import Rank2.Internal.Direction

/-! Polynomial data of a rationally parametrized surface. The two
non-normalized endpoint vectors suffice to express the defect, so a
change of endpoint chart during the scan is harmless. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Surface
open Plain (Ix)

variable {A : Wire} {p : Spin A} {n : ℕ}
    {K : Type} [Field K] [DecidableEq K] {M : Surface 8 K} {y : A K} {t : K}

def incoming (p : Spin A) (i j : Fin 8) (r : Fin 2) : PowerF A :=
  .add (.mul (p.num none (vector i 0)) (p.num (vector i 0) (vector j r)))
    (.mul (p.num none (vector i 1)) (p.num (vector i 1) (vector j r)))

def outgoing (p : Spin A) (i j : Fin 8) (r : Fin 2) : PowerF A :=
  .add (.mul (p.num (vector j r) (vector i 0)) (p.num (vector i 0) none))
    (.mul (p.num (vector j r) (vector i 1)) (p.num (vector i 1) none))

def sig (p : Spin A) (i j : Fin 8) : PowerF A :=
  .add (.mul (p.incoming i j 0) (p.num (vector j 0) none))
    (.mul (p.incoming i j 1) (p.num (vector j 1) none))

def tag (p : Spin A) (i : Fin 8) (u : Ix) : PowerF A :=
  .mul (p.num (vector i u.1) none) (p.num none (vector i u.2))

def trace (p : Spin A) (i j : Fin 8) (u : Ix) : PowerF A :=
  .sub (.sub (.mul (p.num (vector j u.1) none) (p.incoming i j u.2))
      (.mul (p.outgoing i j u.1) (p.num none (vector j u.2))))
    (.mul (p.sig i j) (SquareF.unit A u.1 u.2))

def mark (p : Spin A) (i j : Fin 8) (u v : Ix) : PowerF A :=
  .sub (.mul (p.trace i j u) (p.tag i v)) (.mul (p.tag j u) (p.trace i i v))

def cross (p : Spin A) : PowerF A :=
  .sub (.mul (p.sig 2 3) (p.sig 0 1)) (.mul (p.sig 2 1) (p.sig 0 3))

def slots : Fin 6 → Fin 8 := ![0,1,2,3,4,5]

theorem Degree.incoming (h : Degree p n) (i j : Fin 8) (r : Fin 2) :
    (p.incoming i j r).bound ≤ n+n :=
  max_le (Nat.add_le_add (h.ent _ _) (h.ent _ _)) (Nat.add_le_add (h.ent _ _) (h.ent _ _))

theorem Degree.outgoing (h : Degree p n) (i j : Fin 8) (r : Fin 2) :
    (p.outgoing i j r).bound ≤ n+n :=
  max_le (Nat.add_le_add (h.ent _ _) (h.ent _ _)) (Nat.add_le_add (h.ent _ _) (h.ent _ _))

theorem Degree.sig (h : Degree p n) (i j : Fin 8) : (p.sig i j).bound ≤ 3*n :=
  (max_le (Nat.add_le_add (h.incoming _ _ _) (h.ent _ _))
    (Nat.add_le_add (h.incoming _ _ _) (h.ent _ _))).trans (by omega)

theorem Degree.tag (h : Degree p n) (i : Fin 8) (u : Ix) : (p.tag i u).bound ≤ 2*n :=
  (Nat.add_le_add (h.ent _ _) (h.ent _ _)).trans (by omega)

theorem Degree.trace (h : Degree p n) (i j : Fin 8) (u : Ix) :
    (p.trace i j u).bound ≤ 3*n :=
  max_le (max_le ((Nat.add_le_add (h.ent _ _) (h.incoming _ _ _)).trans (by omega))
    ((Nat.add_le_add (h.outgoing _ _ _) (h.ent _ _)).trans (by omega)))
    (Nat.add_le_add (h.sig _ _) (SquareF.unit_deg A _ _))

theorem Degree.mark (h : Degree p n) (i j : Fin 8) (u v : Ix) :
    (p.mark i j u v).bound ≤ 5*n :=
  max_le ((Nat.add_le_add (h.trace _ _ _) (h.tag _ _)).trans (by omega))
    ((Nat.add_le_add (h.tag _ _) (h.trace _ _ _)).trans (by omega))

theorem Degree.cross (h : Degree p n) : p.cross.bound ≤ 6*n :=
  (max_le (Nat.add_le_add (h.sig _ _) (h.sig _ _))
    (Nat.add_le_add (h.sig _ _) (h.sig _ _))).trans (by omega)

def surface (p : Spin A) (y : A K) (t : K) : Surface 8 K :=
  Matrix.of fun i j => (p.num i j).atValue y t

theorem surface_sig (p : Spin A) (y : A K) (t : K) (i j : Fin 8) :
    (p.sig i j).atValue y t =
      Plain.signal (p.surface y t).lhs (p.surface y t).mid (p.surface y t).rhs i j := by
  simp only [sig,incoming,PowerF.at_add,PowerF.at_mul,Plain.signal,Matrix.mul_apply,
    Fin.sum_univ_two]
  rfl

theorem surface_tag (p : Spin A) (y : A K) (t : K) (i : Fin 8) (u : Ix) :
    (p.tag i u).atValue y t = Plain.tag (p.surface y t).lhs (p.surface y t).rhs i u.1 u.2 := by
  simp only [tag,PowerF.at_mul,Plain.tag,Matrix.mul_apply,Fintype.sum_unique]
  rfl

theorem surface_trace (p : Spin A) (y : A K) (t : K) (i j : Fin 8) (u : Ix) :
    (p.trace i j u).atValue y t =
      Plain.trace (p.surface y t).lhs (p.surface y t).mid (p.surface y t).rhs i j u.1 u.2 := by
  rw [trace,PowerF.at_sub,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,PowerF.at_mul,
    surface_sig,SquareF.ev_cell,SquareF.ev_unit,Plain.trace,Matrix.mul_assoc]
  simp only [incoming,outgoing,PowerF.at_add,PowerF.at_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_unique,Fin.sum_univ_two]
  rfl

theorem surface_mark (p : Spin A) (y : A K) (t : K) (i j : Fin 8) (u v : Ix) :
    (p.mark i j u v).atValue y t =
      Plain.mark (p.surface y t).lhs (p.surface y t).mid (p.surface y t).rhs i j u v := by
  rw [mark,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,surface_trace,surface_trace,
    surface_tag,surface_tag,Plain.mark]

theorem Fits.surface (h : Fits p y t M) : p.surface y t = p.base.atValue y t • M := by
  ext i j
  exact h.entry i j

theorem Fits.sig (h : Fits p y t M) (i j : Fin 8) :
    (p.sig i j).atValue y t =
      p.base.atValue y t ^ 3 * Plain.signal M.lhs M.mid M.rhs i j := by
  rw [surface_sig,h.surface]
  exact Plain.signal_smul _

theorem Fits.tag (h : Fits p y t M) (i : Fin 8) (u : Ix) :
    (p.tag i u).atValue y t = p.base.atValue y t ^ 2 * Plain.tag M.lhs M.rhs i u.1 u.2 := by
  rw [surface_tag,h.surface]
  exact congrFun (congrFun (Plain.tag_smul (a := M.lhs) (b := M.rhs) (i := i)
    (p.base.atValue y t)) u.1) u.2

theorem Fits.mark (h : Fits p y t M) (i j : Fin 8) (u v : Ix) :
    (p.mark i j u v).atValue y t =
      p.base.atValue y t ^ 5 * Plain.mark M.lhs M.mid M.rhs i j u v := by
  rw [surface_mark,h.surface]
  exact Plain.mark_smul _

theorem Fits.cross (h : Fits p y t M) :
    p.cross.atValue y t = p.base.atValue y t ^ 6 * minor M.lhs M.mid M.rhs slots := by
  rw [Spin.cross,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,h.sig,h.sig,h.sig,h.sig,minor]
  simp only [slots,Matrix.cons_val]
  ring

end Rank2.Internal.Sack.Spin

