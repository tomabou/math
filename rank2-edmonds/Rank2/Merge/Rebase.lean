import Rank2.Merge.Displace
import Rank2.OnlineLocal.Sum

/-! Translating a chart. Only the diagonal of the rectangular sandwich
is formed, by dot products after the tall multiplication. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open Elim
variable [DecidableEq K] {M N G B W : ℕ}

abbrev Diag (I T : Type) := Both (Table I Scalar) (Both (Mat I T) (Mat T I))

def adjust (I T : Type) [Fintype I] [Fintype T] [Online.Address T] : Code (Diag I T) (Table I Scalar) :=
  .tab fun i => .add (.atIdx .fst i)
    (.fixedSum fun j => .mul (.get (.seq .snd .fst) i j) (.get (.seq .snd .snd) j i))

def adjustH (N h b : ℕ) := h+(N*(b+h+3+3)+2)+3

theorem adjust_ok {I T : Type} [Fintype I] [Fintype T] [Online.Address T] {L : Matrix I T K}
    {R : Matrix T I K} {Z : I → K}
    (hi : Fintype.card I ≤ M) (ht : Fintype.card T ≤ N) (hn : 0 < N)
    (hl : Small g b L) (hr : Small g h R) (hz : ∀ i, height g (Z i) ≤ h) :
    Cost g (adjust I T) (Z,L,R) (fun j => Z j + (L*R) j j) (16*(M*N)) (adjustH N h b) := by
  have h₀ : Cost g (.fst : Code (Diag I T) _) (Z,L,R) Z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz⟩
  have h₁ : Cost g (.seq .snd .fst : Code (Diag I T) (Mat I T)) (Z,L,R) L 0 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hl⟩
  have h₂ : Cost g (.seq .snd .snd : Code (Diag I T) (Mat T I)) (Z,L,R) R 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hr⟩
  have hc := Cost.table (fun i => (h₀.get i).add
    (Cost.fixedSum (fun j => (h₁.cell i j).mul (h₂.cell j i))))
  refine hc.weaken ?_ (by unfold adjustH; gcongr)
  have hm := Nat.le_mul_of_pos_right M hn
  have hx := Nat.mul_le_mul hi ht
  ring_nf at hx hm ⊢
  omega

local notation "T" => Block s c
local notation "J" => Slot u r

structure Kit (s c u r : ℕ) where
  sq : MM.Product (Block s c) (Block s c) (Block s c)
  wide : MM.Product (Block s c) (Slot u r) (Block s c)
  tall : MM.Product (Slot u r) (Block s c) (Block s c)
  sv : Elim.Solve (Block s c) (Block s c)

structure Works (p : Kit s c u r) (N M B G w : ℕ) : Prop where
  pos : 0 < N
  le : N ≤ M
  block : Fintype.card T ≤ N
  slot : Fintype.card J ≤ M
  sq : MM.Valid p.sq w B
  wide : MM.Valid p.wide w B
  tall : MM.Valid p.tall w B
  sv : Gauss p.sv w (4*N) G

def rebase (p : Kit s c u r) : Code (Moving s c u r) (Chart s c u r) :=
  let C : Code (Moving s c u r) (Mat T T) := .seq .fst (.seq .fst .snd)
  let Z : Code (Moving s c u r) (Table J Scalar) := .seq .fst (.seq .snd .fst)
  let L : Code (Moving s c u r) (Mat J T) := .seq .fst (.seq .snd (.seq .snd .fst))
  let R : Code (Moving s c u r) (Mat T J) := .seq .fst (.seq .snd (.seq .snd .snd))
  let S := displace u r p.sq p.sv
  let CS := Code.call p.sq C S
  let LS := Code.call p.tall L S
  .pair (.pair .snd (.call Cost.plusM C (.call p.sq CS C)))
    (.pair (.seq (.pair Z (.pair LS R)) (adjust J T))
      (.pair (.call Cost.plusM L (.call p.tall LS C))
        (.call Cost.plusM R (.call p.wide CS R))))

def rebaseH (M N B G h : ℕ) :=
  let l := prodH M B h (displaceH M N B G h)
  let j := h+prodH M B l h+3
  h+j+l+adjustH N h l

theorem rebase_ok {p : Kit s c u r} (hp : Works p N M B G w)
    (ha : Low g h (Chart s c u r) a) (hy : Stage.Bounded g h y) (hl : Legal a.1 y) :
    Cost g (rebase p) (a,y) (recenter a y) (270*(M*N)+20*w) (rebaseH M N B G h) := by
  let D := Moving s c u r
  have hc : Cost g (.seq .fst (.seq .fst .snd) : Code D (Mat T T))
      (a,y) (Matrix.of a.1.2) 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.1.2⟩
  have hz : Cost g (.seq .fst (.seq .snd .fst) : Code D (Table J Scalar))
      (a,y) a.2.1 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.1⟩
  have h₁ : Cost g (.seq .fst (.seq .snd (.seq .snd .fst)) : Code D (Mat J T))
      (a,y) (Matrix.of a.2.2.1) 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.2.1⟩
  have h₂ : Cost g (.seq .fst (.seq .snd (.seq .snd .snd)) : Code D (Mat T J))
      (a,y) (Matrix.of a.2.2.2) 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.2.2.2⟩
  have ht := hp.block.trans hp.le
  have hs := displace_ok hp.sq hp.sv hp.block hp.pos hp.le ha hy hl
  have hCS := hc.matMul hs hp.sq ht ht ht
  have hLS := h₁.matMul hs hp.tall hp.slot ht ht
  have hC := hc.matAdd (hCS.matMul hc hp.sq ht ht ht)
  have hL := h₁.matAdd (hLS.matMul hc hp.tall hp.slot ht ht)
  have hR := h₂.matAdd (hCS.matMul h₂ hp.wide ht ht hp.slot)
  have hZ := (hz.pair (hLS.pair h₂)).seq (adjust_ok hp.slot hp.block hp.pos
    hLS.expr.2 h₂.expr.2 (fun j => show height g (a.2.1 j) ≤ h from hz.low j))
  have hX := Cost.snd (A:=Chart s c u r) a (show Low g h (Point s) y from hy)
  have hr := (hX.pair hC).pair (hZ.pair (hL.pair hR))
  refine hr.weaken ?_ ?_
  · have h₁ := area_bound hp.pos (Or.inl ⟨hp.block,ht⟩) hp.le (by decide : 9 ≤ 9)
    have h₂ := area_bound hp.pos (Or.inl ⟨hp.block,hp.slot⟩) hp.le (by decide : 9 ≤ 9)
    have h₃ := area_bound hp.pos (Or.inr ⟨hp.slot,hp.block⟩) hp.le (by decide : 9 ≤ 9)
    unfold Cost.plusW
    omega
  · unfold rebaseH; dsimp only; omega

end Rank2.Merge
