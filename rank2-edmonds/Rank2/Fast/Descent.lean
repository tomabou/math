import Rank2.Fast.Nodes

/-! Propagating a suffix down one edge. The unbounded polynomial G
tracks the meaning of the stored suffix but is not passed to the code. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code
variable {N : ℕ}

def room (n h u : ℕ) := u + (nodeH n h + 2*n + 1)*n
def charge (n h u : ℕ) := u + nodeH n h + 2*n
def downBits (P : ℕ[X]) (b n h u : ℕ) :=
  nodeBits P b n h + P.eval (b+n+(room n h u+2))

theorem room_step (hn : 0 < n) :
    room n h (charge n h u) ≤ room (2*n) h u := by
  have he := nodeH_mono (show n ≤ 2*n by omega) h
  have hw := Nat.mul_le_mul_right n he
  have hz := Nat.le_mul_of_pos_right (nodeH n h+2*n+1) hn
  unfold room charge
  ring_nf at hw hz ⊢
  omega

theorem room_le (hn : 0 < n) : u+nodeH n h ≤ room (2*n) h u := by
  apply le_trans _ (room_step hn)
  unfold room charge
  omega

theorem down_step (P : ℕ[X]) (b h u : ℕ) (hn : 0 < n) :
    downBits P b n h (charge n h u) ≤ downBits P b (2*n) h u := by
  have he : n ≤ 2*n := by omega
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (treeBits_mono P b 2 (h+5) he) _) _)
    (eval_mono P (Nat.add_le_add (Nat.add_le_add_left he _)
      (Nat.add_le_add_right (room_step hn) _)))

theorem window_packed (hl : 2*n ≤ N) (hp : Packed g u (poly (slice N (2*n) p)))
    (hq : Packed g v q) (hs : q.natDegree ≤ n) :
    Packed g (u+v+2*n) (poly (slice N n (p*q))) := by
  have ht := hp.low_product (hq.cut (2*n)) (2*n)
  let f : Fin n → ℕ := fun i => n+i.val
  have he : slice N n (p*q) =
      fun i : Fin n => (cut (2*n) (poly (slice N (2*n) p) * cut (2*n) q)).coeff (f i) := by
    funext i
    rw [agree_cut _ _ _ (show f i < 2*n by unfold f; omega)]
    have hc := transfer_window hl i p q hs
    rw [cut,vec_poly] at hc
    exact hc.symm
  rw [he]
  exact ht.reindex f

abbrev Down (d n : ℕ) := Code (Args d n) (Point n)
def node (p : Tree d 2 n) (i : Fin 2) : Code (Args d (2*n)) (Point (2*n)) :=
  (.pair .fst (fetch (.seq .snd .fst) (half i)) : Code (Args d (2*n)) _).seq (make p)

def send (p : Tree d 2 n) (f : Conv d (2*n)) (i : Fin 2) :
    Code (Args d (2*n)) (Args d n) :=
  .pair .fst (.pair (fetch (.seq .snd .fst) (half i))
    (.seq (.pair .fst (.pair (.seq .snd .snd) (node p i.rev))) (sliced f (tailIndex n))))

def portion (x : Fin (2*n) → K) (i : Fin 2) := fun j => x (half i j)

variable {x : Fin (2*n) → K} {z : Fin d → K} {r' : Tree d 2 n} {f : Conv d (2*n)}
  [DecidableEq K]

theorem send_ok (hn : Dyad n) (hl : 2*n ≤ N) (hp : Builds r' w P)
    (hf : Multiplies f v P) (hz : Stage.Alphabet g b z) (hx : Stage.Bounded g h x)
    (hg : Packed g u (poly (slice N (2*n) p))) (i : Fin 2) :
    let q := kernel (portion x i.rev)
    Meets ((send r' f i).run (height g) (z,x,slice N (2*n) p))
      (z,portion x i,slice N n (p*q)) (w+v+26*n) (downBits P b (2*n) h u) ∧
      Packed g (charge n h u) (poly (slice N n (p*q))) := by
  let y := slice N (2*n) p
  let a : Args d (2*n) K := (z,x,y)
  let q := kernel (portion x i.rev)
  let B := room (2*n) h u
  have hb : u + nodeH n h ≤ B := room_le hn.pos
  have h₀ : Meets ((Code.fst : Code (Args d (2*n)) _).run (height g) a) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.seq .snd .fst : Code (Args d (2*n)) _).run (height g) a) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .snd .snd : Code (Args d (2*n)) _).run (height g) a) y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Stage.Bounded g h (portion x i.rev) := fun j => hx _
  obtain ⟨hm,hk⟩ := make_ok hp hn hz h₃
  have hc := seq_meets (pair_meets h₀ (fetch_ok h₁ (half i.rev))) hm
  have hf' := sliced_ok hf hz (hg.mono (show u ≤ B by omega))
    (hk.mono (show nodeH n h ≤ B by omega)) (tailIndex n)
  rw [vec_poly] at hf'
  have he : (fun j : Fin n => (cut (2*n) (poly y) * cut (2*n) q).coeff (tailIndex n j).val)
      = slice N n (p*q) := funext fun j => transfer_window hl j _ _ (kernel_deg _)
  rw [he] at hf'
  have hw := pair_meets h₀ (pair_meets (fetch_ok h₁ (half i))
    (seq_meets (pair_meets h₀ (pair_meets h₂ hc)) hf'))
  refine ⟨hw.weaken (by omega) ?_,window_packed hl hg hk (kernel_deg _)⟩
  have hu := treeBits_mono P b 2 (h+5) (by omega : n ≤ 2*n)
  unfold downBits nodeBits
  unfold B at *
  omega

end Rank2.Fast

