import Rank2.Fast.Lookup
import Mathlib.Algebra.Polynomial.Roots

/-! Selecting a genuine nonzero evaluation by scanning a computed
array. No scalar index or table of roots is supplied to the program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code

theorem some_nonzero (hp : Short n p) (h₀ : p ≠ 0) {x : Fin n → K}
    (hx : Function.Injective x) : ∃ i, p.eval (x i) ≠ 0 := by
  classical
  by_contra! he
  have ht : p.natDegree < n := by
    rw [natDegree_lt_iff_degree_lt h₀,degree_lt_iff_coeff_zero]
    exact hp
  have hh : Finset.univ.image x ⊆ p.roots.toFinset := by
    rintro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots h₀).mpr (he i))
  have hc := (Finset.card_le_card hh).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' p))
  rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin] at hc
  omega

def points (hd : n ≤ d) (z : Fin d → K) := fun i : Fin n => z (i.castLE hd)

def sample (hd : n ≤ d) : Code (SeriesIn d n) (Point n) :=
  fetch .fst (fun i => i.castLE hd)

def look (hn : 0 < n) (e : Down d n) : Code (Args d n) Scalar :=
  (e.seq (seek ⟨0,hn⟩)).keep
    (.read (.seq .fst (.seq .snd .fst)) (.seq .snd .snd))

def hit (hn : 0 < n) (hd : n ≤ d) (e : Down d n) : Code (SeriesIn d n) Scalar :=
  (.pair .fst (.pair (sample hd) .snd) : Code (SeriesIn d n) _).seq (look hn e)

variable [DecidableEq K] {e : Down d n} {z : Fin d → K}

theorem look_ok (hn : 0 < n) (he : Evaluates e w P) (hz : Stage.Alphabet g b z)
    {x : Fin n → K} (hx : Stage.Bounded g h x) (hi : Function.Injective x)
    (hp : Stage.Bounded g h (vec n p)) (hs : Short n p) (h₀ : p ≠ 0) :
    ∃ i, Meets ((look hn e).run (height g) (z,x,vec n p)) (x i) (w+4*n+3)
      (P.eval (b+n+h)) ∧ p.eval (x i) ≠ 0 := by
  have hc := he K g b h z x (vec n p) hz hx hp
  have heq : tests (vec n p) x = fun i => p.eval (x i) := by
    funext i
    rw [tests,← eval_poly,hs.encode]
  rw [heq] at hc
  obtain ⟨l,i,hl,hit,miss⟩ := seek_ok g (fun j => p.eval (x j)) ⟨0,hn⟩
  have hv : l = true := by
    cases l
    · obtain ⟨j,hj⟩ := some_nonzero hs h₀ hi
      exact (hj (miss rfl j)).elim
    · rfl
  have h₁ : Meets ((.read (.seq .fst (.seq .snd .fst)) (.seq .snd .snd) :
      Code (Both (Args d n) (Result n)) _).run (height g) ((z,x,vec n p),l,i)) (x i) 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨i,(keep_meets (seq_meets hc hl) h₁).weaken (by omega) (by omega),hit hv⟩

theorem hit_ok (hn : 0 < n) (hd : n ≤ d) (he : Evaluates e w P)
    (hz : Stage.Alphabet g b z) (hp : Stage.Bounded g h (vec n p))
    (hs : Short n p) (h₀ : p ≠ 0) :
    ∃ x, Meets ((hit hn hd e).run (height g) (z,vec n p)) x (w+8*n+3)
      (P.eval (b+n+(b+h))) ∧ x ∈ Set.range z ∧ p.eval x ≠ 0 := by
  have hx : Stage.Bounded g (b+h) (points hd z) :=
    fun i => (hz.2 _).trans (Nat.le_add_right ..)
  have hi : Function.Injective (points hd z) :=
    fun i j e => Fin.ext (congrArg (@Fin.val d) (hz.1 e))
  obtain ⟨i,ht,hv⟩ := look_ok hn he hz hx hi (hp.mono (Nat.le_add_left ..)) hs h₀
  let a : SeriesIn d n K := (z,vec n p)
  have h₁ : Meets ((Code.fst : Code (SeriesIn d n) _).run (height g) a) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (SeriesIn d n) _).run (height g) a) (vec n p) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw := pair_meets h₁ (pair_meets (fetch_ok h₁ (fun i => i.castLE hd)) h₂)
  exact ⟨_,(seq_meets hw ht).weaken (by omega) (by omega),⟨_,rfl⟩,hv⟩

end Rank2.Fast

