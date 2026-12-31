import Rank2.OnlineLocal.Sum
import Rank2.Large.BlockProgram
import Rank2.Forest.Scalar

/-! Access to sparsely represented columns. A deck contains no field
values. Its generators refer to preceding tables, through programs
whose work is counted every time the entry is looked up. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Run Code Forest

structure Deck (W : Wire) (T U : Type) where
  slots : U → Finset T
  probe : T → U → Code W Scalar

namespace Deck
variable {I J T U K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {n w H G b j k a t : ℕ} {g : Gauge K} {E : Wire} {x : E K}
  {m : Scheme n w H G} {M : Matrix I T K} {L : Matrix I T K} {R : Matrix T J K}
  {S C : Matrix T T K} {A : Matrix T U K} {D : Deck E T U}
  {W B : Finset T} {Y : Finset I} {Z : Finset J}
  {l : Code E (Mat I T)} {c : Code E (Mat T T)} {r : Code E (Mat T J)}
  {d : Code E (Mat W W)} {q : Code E (Mat Z Y)}

structure Good (D : Deck E T U) (g : Gauge K) (b a t : ℕ) (x : E K) (A : Matrix T U K) : Prop where
  width : ∀ j, (D.slots j).card ≤ a
  outside : ∀ i j, i ∉ D.slots j → A i j = 0
  read : ∀ j, ∀ i ∈ D.slots j, Gives g (D.probe i j) x (A i j) t b

def applyTo (D : Deck E T U) (Y : Finset I) (p : Code E (Mat I T)) :=
  matrix fun (i : Y) (j : U) => fixedSum fun k : D.slots j =>
    Code.mul (get p i.val k.val) (D.probe k.val j)

def price (n a t : ℕ) := n * (n * (a*(t+6) + 3) + 2)

omit [DecidableEq I] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U] [DecidableEq T] [Online.Address T] in
theorem Good.supported_sum (hd : D.Good g b a t x A) (M : Matrix I T K) (i : I) (j : U) :
    (M*A) i j = ∑ k : D.slots j, M i k.val * A k.val j := by
  rw [Matrix.mul_apply]
  symm
  exact Fintype.sum_of_injective _ (Subtype.val_injective (p := (· ∈ D.slots j))) _ _
    (fun k hk => by
      rw [hd.outside k j (fun h => hk ⟨⟨k,h⟩,rfl⟩),mul_zero])
    (fun _ => rfl)

theorem bound (n H G b : ℕ) (hn : 0 < n) :
    n*(b+b+2+3)+2 ≤ Scheme.roof n H G b 1 := by
  have h₁ : (b+b)*n ≤ (b+b)*(n*n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hn)
  have h₂ : 5*n ≤ Elim.peakBound (4*n) (b+2) G := by
    unfold Elim.peakBound Elim.sBound Elim.uBound Elim.schurH multH
    omega
  rw [add_mul,add_mul] at h₁
  rw [mul_add,mul_add,mul_add,mul_comm n b]
  rw [Scheme.roof,Scheme.roof,Scheme.raiseH,prodH,Elim.limit]
  unfold vol
  omega

omit [DecidableEq T] [Online.Address I] [Online.Address U] in
theorem Good.applied (hd : D.Good g b a t x A) (hp : m.Done g b x l L 0)
    (hi : Fintype.card Y ≤ n) (hu : Fintype.card U ≤ n) (ha : a ≤ n)
    (hc : price n a t ≤ w) :
    m.Done g b x (D.applyTo Y l) (axes K Y*L*A) 1 := by
  rw [axes_mul]
  have hh (i : Y) (j : U) :
      Gives g (fixedSum (fun k : D.slots j => Code.mul (get l i.val k.val)
        (D.probe k.val j))) x ((L.submatrix (↑) id * A) i j)
        (a*(t+6)+1) (Scheme.roof n H G b 1) := by
    rw [hd.supported_sum]
    have hs (k : D.slots j) : Gives g (Code.mul (get l i.val k.val) (D.probe k.val j)) x
        (L i.val k.val * A k.val j) (4+(t+1)) (b+b+2) := by
      have hx : Gives g (get l i.val k.val) x (L i.val k.val) 4 b :=
        ⟨(get_meets i.val k.val hp.expr.1).weaken (by simp) le_rfl,hp.expr.2 _ _⟩
      exact hx.mul (hd.read j k.val k.2)
    have hc := hd.width j
    have hv := Gives.fixedSum hs
    rw [Fintype.card_coe,show 4+(t+1)+1 = t+6 by omega] at hv
    exact hv.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (hc.trans ha)) _).trans (bound _ _ _ _ m.pos))
  refine ⟨(matrix_meets (fun i j => (hh i j).meets)).weaken ?_ le_rfl,fun i j => (hh i j).small⟩
  rw [one_mul]
  exact (Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _)).trans hc

def action (D : Deck E T U) (m : Scheme n w H G) (Y : Finset I) (Z : Finset J) (B W : Finset T)
    (l : Code E (Mat I T)) (c : Code E (Mat T T)) (r : Code E (Mat T J))
    (d : Code E (Mat W W)) (q : Code E (Mat Z Y)) :=
  m.action Y Z B W l c r d q (D.applyTo B c) (D.applyTo W c) (D.applyTo Y l)

theorem Good.action {Q : Matrix Z Y K} (h : D.Good g b a t x A)
    (hl : m.Done g b x l L 0) (hc : m.Done g b x c C 0) (hr : m.Done g b x r R 0)
    (hd : m.Done g b x d (sectionM S W) 0) (hq : m.Done g b x q Q 0)
    (hw : Supported W S)
    (hi : Fintype.card Y ≤ n) (hj : Fintype.card Z ≤ n) (ht : Fintype.card W ≤ n)
    (hb : Fintype.card B ≤ n) (hu : Fintype.card U ≤ n) (ha : a ≤ n)
    (hp : price n a t ≤ w) :
    m.Done g b x (D.action m Y Z B W l c r d q)
      (axes K B * inner C S L R (raise Y Z Q) * A) 21 :=
  Scheme.action_ok hl hc hr hd hq (h.applied hc hb hu ha hp) (h.applied hc ht hu ha hp)
    (h.applied hl hi hu ha hp) hw hi hj ht hb hu

end Deck
end Rank2.Large
