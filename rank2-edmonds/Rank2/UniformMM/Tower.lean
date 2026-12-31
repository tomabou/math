import Rank2.UniformMM.Prices

/-! Iteration without an oracle for dimensions. Each of the three new
widths is obtained from the previous one by addition with a fixed bound.
All recursive subprogram occurrences are billed, including shared ones. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM.Formula Emission

structure Engine where
  h : ℕ
  w : ℕ
  q : ℕ
  prog : Product h w q

variable {i j k r L : ℕ}

def transport {u v s h w q : ℕ} (hu : u = h) (hv : v = w) (hs : s = q)
    (p : Product u v s) : Product h w q := hu ▸ hv ▸ hs ▸ p

theorem width_eq (n i : ℕ) : (copies n 0 i).val = i*n := by
  rw [copies_val, Nat.zero_add, Nat.mul_comm]

def next (T : Rules i j k r) (E : Engine) : Engine :=
  let a := copies E.h 0 i
  let b := copies E.w 0 j
  let c := copies E.q 0 k
  ⟨a.val, b.val, c.val, (transport (width_eq _ _).symm (width_eq _ _).symm
    (width_eq _ _).symm (level T E.prog)).charge (a.work + b.work + c.work + 6)⟩

def stepC (i j k : ℕ) := (3*i+1)+(3*j+1)+(3*k+1)+6

theorem pack_eq {a b c h w q : ℕ} (x : a = h) (y : b = w) (z : c = q)
    (p : Product a b c) (v : ℕ) :
    (⟨h,w,q,(transport x y z p).charge v⟩ : Engine) = ⟨a,b,c,p.charge v⟩ := by
  subst h w q
  rfl

theorem next_eq (T : Rules i j k r) (E : Engine) :
    next T E = ⟨i*E.h,j*E.w,k*E.q,(level T E.prog).charge (stepC i j k)⟩ := by
  simp only [next, pack_eq, copies_work]
  rfl

def tower (T : Rules i j k r) : ℕ → Engine
  | 0 => ⟨1,1,1,scalar.charge 4⟩
  | t+1 => next T (tower T t)

theorem dims (T : Rules i j k r) (t : ℕ) :
    (tower T t).h = i^t ∧ (tower T t).w = j^t ∧ (tower T t).q = k^t := by
  induction t with
  | zero => simp [tower]
  | succ t ih => simp only [tower, next_eq, ih.1, ih.2.1, ih.2.2, pow_succ', and_self]

variable {F : MM.Formula i j k r}

theorem side_le {u v t : ℕ} (hv : 0 < v) (hu : u*v ≤ r) : u^t ≤ r^t :=
  Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ hv).trans hu) _

theorem area_le {u v t : ℕ} (hu : u*v ≤ r) : u^t*v^t ≤ r^t := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hu _

theorem tower_valid (hf : F.Bounded L) (ha : Areas i j k r) (t : ℕ) :
    MM.Valid (tower (freeze F) t).prog.code
      (constant i j k r L * (t+1)*r^t) (t*extra i j k r L) := by
  induction t with
  | zero =>
    simp only [tower, code_charge, pow_zero, mul_one, zero_mul]
    exact scalar_valid.weaken (by unfold constant; omega) le_rfl
  | succ t ih =>
    rw [tower, next_eq]
    dsimp only [code_charge]
    have hs := level_valid hf ha.rPos ih
    obtain ⟨a,b,c⟩ := dims (freeze F) t
    apply hs.weaken _ (by rw [Nat.succ_mul])
    rw [a,b,c]
    apply (expand_scale _ _ _ _ _ _ (area_le ha.ij) (area_le ha.ik) (area_le ha.kj)
      (side_le ha.jPos ha.ij) (side_le ha.jPos ha.kj) (Nat.one_le_pow _ _ ha.rPos)).trans
    have hc : expandWork i j k r L 1 1 1 0 ≤ constant i j k r L * r :=
      (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ ha.rPos)
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right (r^t) hc) _).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

def towerC (i j k r L : ℕ) := 31 + levelC i j k r L + stepC i j k

theorem tower_work (hf : F.Bounded L) (ha : Areas i j k r) (t : ℕ) :
    (tower (freeze F) t).prog.work ≤ towerC i j k r L * (t+1)*r^t := by
  induction t with
  | zero =>
    simp only [tower, pow_zero, mul_one]
    change 31 ≤ _
    unfold towerC
    omega
  | succ t ih =>
    rw [tower, next_eq]
    dsimp only [charge]
    let E := tower (freeze F) t
    obtain ⟨a,b,c⟩ := dims (freeze F) t
    have hR := Nat.one_le_pow t r ha.rPos
    have h := level_bound E.prog hf ha (R := r^t)
      (by unfold E; rw [a,b]; exact area_le ha.ij)
      (by unfold E; rw [a,c]; exact area_le ha.ik)
      (by unfold E; rw [c,b]; exact area_le ha.kj)
      (by unfold E; rw [a]; exact side_le ha.jPos ha.ij)
      (by unfold E; rw [c]; exact side_le ha.jPos ha.kj) hR
    let V := levelC i j k r L
    let S := stepC i j k
    let C := towerC i j k r L
    have hc : V+S ≤ C*r :=
      (show V+S ≤ C by unfold C V S towerC; omega).trans (Nat.le_mul_of_pos_right _ ha.rPos)
    calc
      _ ≤ (r * (C*(t+1)*r^t) + V*r^t) + S*r^t :=
        Nat.add_le_add (h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left r ih) _))
          (Nat.le_mul_of_pos_right _ hR)
      _ = r * (C*(t+1)*r^t) + (V+S)*r^t := by ring
      _ ≤ r * (C*(t+1)*r^t) + (C*r)*r^t :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = C*(t+1+1)*r^(t+1) := by ring

end Rank2.UniformMM
