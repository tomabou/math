import Rank2.Fast.Tree

/-! Costed product trees. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def child (p : Tree d c n) (i : Fin 2) : Code (Source d c (2*n)) (Point (c*n)) :=
  (.pair .fst (fetch .snd (half i)) : Code (Source d c (2*n)) (Source d c n)).seq p

def glue (p : Tree d c n) (q : Conv d (c*n)) : Tree d c (2*n) :=
  (.pair .fst (.pair (child p 0) (child p 1)) : Code (Source d c (2*n)) _).seq
    (q.seq (cast (show 2*(c*n) = c*(2*n) by ring)))

theorem treeBits_mono (P : ℕ[X]) (b c h : ℕ) (hn : n ≤ m) :
    treeBits P b c n h ≤ treeBits P b c m h :=
  eval_mono P (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left c hn) _)
    (Nat.add_le_add_right (treeH_mono c hn le_rfl) _))

theorem glue_ok (hn : Dyad n) {p : Tree d c n} {q : Conv d (c*n)}
    (hp : Builds p w P) (hq : Multiplies q u P) :
    Builds (glue p q) (2*w+8*n+u) P := by
  intro K _ _ g b h z A hz ha
  let x : Source d c (2*n) K := (z,A)
  have h₀ : Meets ((Code.fst : Code (Source d c (2*n)) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code (Source d c (2*n)) _).run (height g) x) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  let R := fun i => pr (halfRows A i)
  have hs (i : Fin 2) : Short (c*n) (R i) := pr_short hn _
  have hb (i : Fin 2) : Packed g (treeH c n h) (R i) :=
    pr_packed hn _ (fun j => ha _)
  have he (i : Fin 2) : Meets ((child p i).run (height g) x)
      (vec (c*n) (R i)) (n*4+w) (treeBits P b c n h) := by
    have hw := hp K g b h z (halfRows A i) hz (fun _ => ha _)
    exact (seq_meets (pair_meets h₀ (fetch_ok h₁ (half i))) hw).weaken (by omega) (by omega)
  have hw := hq K g b _ z _ _ hz ((hb 0).vec (c*n)) ((hb 1).vec (c*n))
  have hconv : conv (vec (c*n) (R 0)) (vec (c*n) (R 1)) = vec (2*(c*n)) (pr A) := by
    rw [conv,(hs 0).encode,(hs 1).encode,pr_halves]
  dsimp only [R] at hconv
  rw [hconv] at hw
  have hh' := seq_meets (pair_meets h₀ (pair_meets (he 0) (he 1))) (seq_meets hw
    (cast_ok g (show 2*(c*n) = c*(2*n) by ring) (pr A)))
  refine hh'.weaken (by omega) (le_trans ?_ (treeBits_mono P b c h (by omega : n ≤ 2*n)))
  unfold treeBits
  omega

def Tower (d c : ℕ) (s D : ℝ) (P : ℕ[X]) : Prop :=
  ∀ n : ℕ, Dyad n → ∃ (p : Tree d c n) (w : ℕ), Builds p w P ∧ (w:ℝ) ≤ D*(n:ℝ)^s

theorem towers {D s : ℝ} (hs : 1 < s) (hD : 0 < D) (hc : 0 < c) :
    ∃ U : ℝ, 0 < U ∧ ∀ d P, Family d s D P → Tower d c s U P := by
  obtain ⟨U,hu,hbase,hstep⟩ := dilation hs (by norm_num : (0:ℝ) < 2)
    (by positivity : 0 < 8+D*(c:ℝ)^s)
  refine ⟨U,hu,fun d P hf n hn => ?_⟩
  refine dyadic (X := fun n => ∃ (p : Tree d c n) (w : ℕ), Builds p w P ∧
    (w:ℝ) ≤ U*(n:ℝ)^s) ?_ ?_ hn
  · exact ⟨_,_,root_ok d c P,by simpa using hbase⟩
  · intro m hm ih
    obtain ⟨p,w,hp,hw⟩ := ih
    obtain ⟨q,u,hq,hu⟩ := hf (c*m) (Nat.mul_pos hc hm.pos)
    refine ⟨_,_,glue_ok hm hp hq,le_trans ?_ (hstep m)⟩
    push_cast
    linarith only [hw,mul_scale hu,growing hs.le hm.pos]

end Rank2.Fast

