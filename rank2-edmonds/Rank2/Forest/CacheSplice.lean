import Rank2.Forest.CacheSupply

/-! After contraction the terminal basis may grow a second time.
Only its extra columns need a fresh read, with no numerical shift. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Cup
open Code Run Internal Polynomial Transfer Meso Meso.Delay Stripe
open scoped Classical

variable {I T K : Type} [Fintype I] [Fintype T]
    {m n p s a b c d w H h h' : ℕ} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {q : Handler m n p a} {g : Gauge K} {A : Held m n p a K}
    {P : ℕ[X]} {D ε : ℝ} {e : I → Fin p} {r : T → Fin p}

def more (q : Handler m n p a) (e : I → Fin p) (r : T → Fin p) :
    Code (Both (Held m n p a) (Terminal m e)) (Terminal m r) :=
  Cache.refill (cols r) (Cache.loaded (cols e)) (Cache.Locations.direct r).showAll
    .snd (fun t => .seq .fst (q.right t Subtype.val))

theorem more_ok (hr : Room m n p b d w H) (ht : Fintype.card T ≤ 8*b)
    (hs : Serves q g h h' c b d w D ε P H A L C R) (_hd : Small g h R) :
    Meets ((more q e r).run (height g) (A,packRight e R))
      (packRight r R) (pay c d w 0 (cols r \ cols e).card) (max h h') := by
  have hf := (size r).trans ht
  have hu := hs.right (cols r \ cols e : Finset (Fin p)) Subtype.val
    (Cache.remainder hr hf (cols e))
  rw [Fintype.card_coe] at hu
  have ha : Meets ((Code.fst (A := Held m n p a) (B := Terminal m e)).run
      (height g) (A,packRight e R)) A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd (A := Held m n p a) (B := Terminal m e)).run
      (height g) (A,packRight e R)) (packRight e R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := Cache.price hr (roomLine m) hf c 0 (cols r \ cols e).card
  have hj := (roomLeft hr.east).trans hr.mul.large
  have h₀ : (Cache.loaded (cols e)).For (cols e) w := Cache.loaded_ok (cols e) hj
  have h₁ : (Cache.Locations.direct r).showAll.For (cols r) w :=
    Cache.Locations.direct_ok r (ht.trans hr.mul.middle) hj
  have hw := Cache.refill_ok (N := R) (f := cols r)
    (pull := fun t => .seq .fst (q.right t Subtype.val)) h₀ h₁ hj
      ((Nat.mul_le_mul (roomLeft hr.east) hf).trans hr.mul.outer) hb (seq_meets ha hu)
  exact hw.weaken (by unfold pay;omega) (by omega)

abbrev emptyMap (J : Type) : Empty → J := Empty.elim

def blank (A : Wire) (I J : Type) [Fintype I] [Fintype J] : Code A (Mat I J) :=
  matrix fun _ _ => .lit false

theorem blank_ok {J : Type} [Fintype J] {A : Wire} {x : A K} (M : Matrix I J K)
    (hj : Fintype.card J = 0) :
    Meets ((blank A I J).run (height g) x) M (2*Fintype.card I) 0 := by
  have hz := Fintype.card_eq_zero_iff.mp hj
  have he : Delivers g (fun _ _ => .lit false) x M 0 0 :=
    fun _ j => isEmptyElim j
  exact he.pack.weaken (by simp [matCost,mul_comm]) le_rfl

def initial (A : Wire) (n : ℕ) (Y : Memory m p) :=
  Code.pair (blank A (Fin n) ↥(main Y (emptyMap (Line m))))
    (blank A (Line m) ↥(main Y (emptyMap (Line m))))

theorem initial_ok {B : Wire} (x : B K) (Y : Memory m p)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (hn : n ≤ 4*width m) :
    Meets ((initial B n Y).run (height g) x) (pack Y (emptyMap _) L C)
      (12*width m) 0 := by
  have hj : Fintype.card ↥(main Y (emptyMap (Line m))) = 0 := by
    rw [Fintype.card_coe]
    exact Nat.eq_zero_of_le_zero (by simpa using main_size Y (emptyMap (Line m)))
  refine (pair_meets (blank_ok _ hj) (blank_ok _ hj)).weaken ?_ le_rfl
  simp only [Line,Fintype.card_prod,Fintype.card_fin]
  unfold width at *
  omega

theorem terminal_ok {B : Wire} (x : B K) (R : EntryTable m p K) :
    Meets ((blank B (Line m) ↥(cols (emptyMap (Fin p)))).run (height g) x)
      (packRight (emptyMap _) R) (4*width m) 0 := by
  have hj : Fintype.card ↥(cols (emptyMap (Fin p))) = 0 := by
    rw [Fintype.card_coe]
    exact Nat.eq_zero_of_le_zero (by simpa using size (emptyMap (Fin p)))
  refine (blank_ok _ hj).weaken ?_ le_rfl
  simp only [Line,Fintype.card_prod,Fintype.card_fin]
  unfold width
  omega

end Rank2.Forest.Cup
