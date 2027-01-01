import LDMI.LeavesCode

/-! Fixed scalar ranges for each tag in the reduction. These depend
only on the three input dimensions. Vertices carry no data-dependent
information in their names. -/
namespace LDMI
open Reduction

structure Grid {K W : Type} (m : Scale K W) (E X Y B : Type) where
  pub : Range m E
  fst : Range m X
  snd : Range m Y
  slot : Range m B
  extra : Range m (Fin 1)
  l : Range m (E ⊕ X)
  r : Range m (E ⊕ Y)
  sx : Range m (Side E X)
  sy : Range m (Side E Y)
  sides : Range m (Side E X ⊕ Side E Y)
  privateIx : Range m (X ⊕ Y)
  dummy : Range m (Dummies X Y)
  main : Range m (Main E X Y)
  copy : Range m (B ⊕ B)
  aux : Range m ((B ⊕ B) ⊕ (B ⊕ B))
  all : Range m (Arena E X Y B)

def slots (n x y : ℕ) := 12 * (n + x + y) + 1
def scale (K W : Type) (n x y : ℕ) : Scale K W :=
  ⟨⟨n,x,y⟩⟩

abbrev Instance (n x y : ℕ) (K W : Type) := Input (Fin n) (Fin x) (Fin y) K W
abbrev Result (n x y : ℕ) := Option (Triple (Fin n) (Fin x) (Fin y))
abbrev Positions (n x y : ℕ) := Arena (Fin n) (Fin x) (Fin y) (Fin (slots n x y))

set_option synthInstance.maxSize 1200

theorem position_count (n x y : ℕ) :
    Fintype.card (Positions n x y) = 52*n + 50*(x+y) + 5 := by
  simp only [Positions,Arena,Vertex,Main,Side,Dummies,Fintype.card_sum,Fintype.card_fin,slots]
  omega

def loop_size (K W : Type) (n x y : ℕ) :
    Periods (scale K W n x y).dims (Positions n x y) := by
  refine ⟨⟨⟨312,300,300,33⟩,?_⟩,⟨⟨260,250,250,28⟩,?_⟩⟩
  all_goals
    rw [position_count]
    norm_num [Coefficients.eval,scale]
    omega

def grid (K W : Type) (n x y : ℕ) :
    Grid (scale K W n x y) (Fin n) (Fin x) (Fin y) (Fin (slots n x y)) := by
  let e := Axis.fin n ⟨1,0,0,0⟩
  let a := Axis.fin x ⟨0,1,0,0⟩
  let b := Axis.fin y ⟨0,0,1,0⟩
  let t := Axis.fin 1 ⟨0,0,0,1⟩
  let z := Axis.fin (slots n x y) ⟨12,12,12,1⟩
  let l := e.sum a
  let r := e.sum b
  let sx := l.sum e
  let sy := r.sum e
  let sides := sx.sum sy
  let xy := a.sum b
  let D := xy.sum t
  let M := sides.sum D
  let bank := z.sum z
  let U := bank.sum bank
  refine ⟨⟨e,⟨⟨1,0,0,0⟩,?_⟩,?_⟩,⟨a,⟨⟨0,1,0,0⟩,?_⟩,?_⟩,⟨b,⟨⟨0,0,1,0⟩,?_⟩,?_⟩,
    ⟨z,⟨⟨12,12,12,1⟩,?_⟩,?_⟩,⟨t,⟨⟨0,0,0,1⟩,?_⟩,?_⟩,
    ⟨l,⟨⟨1,1,0,0⟩,?_⟩,?_⟩,⟨r,⟨⟨1,0,1,0⟩,?_⟩,?_⟩,
    ⟨sx,⟨⟨2,1,0,0⟩,?_⟩,?_⟩,⟨sy,⟨⟨2,0,1,0⟩,?_⟩,?_⟩,
    ⟨sides,⟨⟨4,1,1,0⟩,?_⟩,?_⟩,⟨xy,⟨⟨0,1,1,0⟩,?_⟩,?_⟩,⟨D,⟨⟨0,1,1,1⟩,?_⟩,?_⟩,
    ⟨M,⟨⟨4,2,2,1⟩,?_⟩,?_⟩,⟨bank,⟨⟨24,24,24,2⟩,?_⟩,?_⟩,⟨U,⟨⟨48,48,48,4⟩,?_⟩,?_⟩,
    ⟨M.sum U,⟨⟨52,50,50,5⟩,?_⟩,?_⟩⟩
  all_goals
    norm_num [Axis.length_eq,Fintype.card_sum,scale,slots,Coefficients.eval,Axis.fits,
      e,a,b,t,z,l,r,sx,sy,sides,xy,D,M,bank,U]
  all_goals omega

def firstPosition (n x y : ℕ) : Positions n x y := .inr (.inl (.inl ⟨0,Nat.zero_lt_succ _⟩))

end LDMI
