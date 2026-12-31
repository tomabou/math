import Rank2.Merge.Ribbon

/-! Constant-width polynomial matrix multiplication. The table of
convolutions is materialized before any coefficient is summed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

abbrev DotInput (d r n : ℕ) := Both (Point d) (Both (Tile r n) (Tile r n))

def plusRows (r n : ℕ) : Code (Table (Fin (r+1)) (Point n)) (Point n) :=
  .tab fun l => .fixedSum fun j => .atIdx (.atIdx .arg j) l

def dot (r : ℕ) (q : Conv d n) (ij : Pos r) : Code (DotInput d r n) (Point (2*n)) :=
  (.tab (fun j : Fin (r+1) =>
    (.pair .fst (.pair (.atIdx (.seq .snd .fst) (ij.1,j))
      (.atIdx (.seq .snd .snd) (j,ij.2))) : Code (DotInput d r n) _).seq q) :
    Code (DotInput d r n) (Table (Fin (r+1)) (Point (2*n)))).seq (plusRows r (2*n))

def cross (r : ℕ) (q : Conv d n) : Code (DotInput d r n) (Tile r (2*n)) :=
  .tab (dot r q)

def dotW (r n w : ℕ) := (r+1)*(4+w+2) + 2*n*(5*(r+1)+1+2)
def crossW (r n w : ℕ) := (r+1)*(r+1)*(dotW r n w+2)
def crossH (P : ℕ[X]) (b r n h : ℕ) := P.eval (b+n+(h+2)) + (h+h+2*n+2+3)*(r+1)+2

variable [DecidableEq K] {A B : Sq r K[X]} {q : Conv d n} {z : Fin d → K}

theorem plusRows_ok (a : Fin (r+1) → Fin n → K) (ha : ∀ i j, height g (a i j) ≤ h) :
    Meets ((plusRows r n).run (height g) a) (fun j => ∑ i, a i j)
      (n*(5*(r+1)+1+2)) ((h+3)*(r+1)+2) := by
  let T := Table (Fin (r+1)) (Point n)
  have hc (j : Fin n) (i : Fin (r+1)) :
      Cell g (.atIdx (.atIdx .arg i) j : Code T _) a (a i j) 4 h :=
    ⟨⟨rfl,le_rfl,by exact Nat.zero_le _⟩,ha i j⟩
  simpa only [plusRows,Fintype.card_fin] using
    (Cell.vector (fun j => Cell.sum (hc j))).1

theorem dot_ok (hq : Multiplies q w P) (hz : Stage.Alphabet g b z)
    (ha : Sized g n h A) (hb : Sized g n h B) (ij : Pos r) :
    Meets ((dot r q ij).run (height g) (z,array n A,array n B))
      (array (2*n) (A*B) ij) (dotW r n w) (crossH P b r n h) := by
  let R := fun j : Fin (r+1) => A ij.1 j * B j ij.2
  let U := fun j => vec (2*n) (R j)
  let X := DotInput d r n
  let x : X K := (z,array n A,array n B)
  let p (j : Fin (r+1)) : Code X (Args d n) :=
    .pair .fst (.pair (.atIdx (.seq .snd .fst) (ij.1,j)) (.atIdx (.seq .snd .snd) (j,ij.2)))
  have hc (j : Fin (r+1)) :
      Meets (((p j).seq q).run (height g) x) (U j) (4+w) (P.eval (b+n+(h+2))) := by
    have hx : Meets ((p j).run (height g) x)
        (z,vec n (A ij.1 j),vec n (B j ij.2)) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hm := hq K g b _ z _ _ hz ((ha.bound ij.1 j).vec n) ((hb.bound j ij.2).vec n)
    rw [conv,(ha.short ij.1 j).encode,(hb.short j ij.2).encode] at hm
    exact (seq_meets hx hm).weaken le_rfl (by omega)
  have hu (j : Fin (r+1)) : Packed g (h+h+2*n) (R j) := by
    refine (ha.bound ij.1 j).product (hb.bound j ij.2) ?_
    rw [two_mul]
    exact (ha.short ij.1 j).mul (hb.short j ij.2)
  have hv := plusRows_ok U (fun j => (hu j).vec _)
  have he : (fun l => ∑ j, U j l) = array (2*n) (A*B) ij := by
    funext l
    simp only [array,vec,U,R,Matrix.mul_apply,finsetSum_coeff]
  rw [he] at hv
  have hw := seq_meets (Code.tab_meets hc) hv
  rw [Fintype.card_fin] at hw
  exact hw.weaken le_rfl (by unfold crossH; omega)

theorem cross_ok (hq : Multiplies q w P) (hz : Stage.Alphabet g b z)
    (ha : Sized g n h A) (hb : Sized g n h B) :
    Meets ((cross r q).run (height g) (z,array n A,array n B))
      (array (2*n) (A*B)) (crossW r n w) (crossH P b r n h) := by
  simpa only [cross,Pos,crossW,Fintype.card_prod,Fintype.card_fin] using
    Code.tab_meets (dot_ok hq hz ha hb)

end Rank2.Merge
