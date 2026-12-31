import Rank2.Merge.Tile

/-! Balanced ordered product with a measured time and peak. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

abbrev Chain (d r k n : ℕ) := Both (Point d) (Table (Fin n) (Tile r k))
abbrev Rope (d r k n : ℕ) := Code (Chain d r k n) (Tile r (k*n))

def topH (P : ℕ[X]) (b r k n h : ℕ) := crossH P b r (k*n) (H r k n h)

def BuildsRope (p : Rope d r k n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ)
    (z : Fin d → K) (a : Fin n → Tile r k K),
    Stage.Alphabet g b z → (∀ i, Low g h (Tile r k) (a i)) →
    Meets (p.run (height g) (z,a)) (array (k*n) (ribbon a)) w (topH P b r k n h)

theorem topH_mono (P : ℕ[X]) (b r k h : ℕ) (hn : n ≤ m) :
    topH P b r k n h ≤ topH P b r k m h := by
  have hh := H_mono r k h hn
  unfold topH crossH
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply eval_mono; gcongr
  · gcongr

def coerceTile (r : ℕ) (e : n = m) : Code (Tile r n) (Tile r m) := by subst m; exact .arg

theorem coerceTile_ok [DecidableEq K] (g : Gauge K) (e : n = m) (A : Sq r K[X]) :
    Meets ((coerceTile r e).run (height g) (array n A)) (array m A) 0 0 := by
  subst m
  exact ⟨rfl,le_rfl,le_rfl⟩

def singleton (d r k : ℕ) : Rope d r k 1 :=
  (.atIdx .snd 0 : Code (Chain d r k 1) _).seq (coerceTile r (Nat.mul_one k).symm)

theorem singleton_ok (d r k : ℕ) (P : ℕ[X]) : BuildsRope (singleton d r k) 2 P := by
  intro K _ _ g b h z a _ _
  have ht : Meets ((atIdx .snd 0 : Code (Chain d r k 1) _).run (height g) (z,a)) (a 0) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh := coerceTile_ok g (Nat.mul_one k).symm (ribbon a)
  have he : array k (ribbon a) = a 0 := by
    funext ij
    simp [array,ribbon,word,tile]
  rw [he] at hh
  exact (seq_meets ht hh).weaken le_rfl (Nat.zero_le _)

def branch (p : Rope d r k n) (i : Fin 2) : Code (Chain d r k (2*n)) (Tile r (k*n)) :=
  (.pair .fst (fetch .snd (half i)) : Code (Chain d r k (2*n)) (Chain d r k n)).seq p

def join (p : Rope d r k n) (q : Conv d (k*n)) : Rope d r k (2*n) :=
  (.pair .fst (.pair (branch p 0) (branch p 1)) : Code (Chain d r k (2*n)) _).seq
    ((cross r q).seq (coerceTile r (show 2*(k*n) = k*(2*n) by ring)))

theorem join_ok (hn : Dyad n) {p : Rope d r k n} {q : Conv d (k*n)}
    (hp : BuildsRope p w P) (hq : Multiplies q u P) :
    BuildsRope (join p q) (2*w+8*n+crossW r (k*n) u) P := by
  intro K _ _ g b h z a hz ha
  let x : Chain d r k (2*n) K := (z,a)
  have h₀ : Meets ((Code.fst : Code (Chain d r k (2*n)) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code (Chain d r k (2*n)) _).run (height g) x) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  let R := fun i => ribbon (fun j => a (half i j))
  have hb (i : Fin 2) : Sized g (k*n) (H r k n h) (R i) :=
    ribbon_ok hn _ (fun j => ha _)
  have he (i : Fin 2) : Meets ((branch p i).run (height g) x)
      (array (k*n) (R i)) (n*4+w) (topH P b r k n h) := by
    have hw := hp K g b h z (fun j => a (half i j)) hz (fun _ => ha _)
    exact (seq_meets (pair_meets h₀ (fetch_ok h₁ (half i))) hw).weaken (by omega) (by omega)
  have hw := cross_ok hq hz (hb 0) (hb 1)
  have heq : R 0 * R 1 = ribbon a := (ribbon_halves a).symm
  rw [heq] at hw
  have hr := seq_meets (pair_meets h₀ (pair_meets (he 0) (he 1))) (seq_meets hw
    (coerceTile_ok g (show 2*(k*n) = k*(2*n) by ring) (ribbon a)))
  refine hr.weaken (by omega) (le_trans ?_ (topH_mono P b r k h (by omega : n ≤ 2*n)))
  unfold topH
  omega

end Rank2.Merge
