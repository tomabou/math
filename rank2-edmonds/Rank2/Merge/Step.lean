import Rank2.Merge.Prepare

/-! Both recursive calls share their alphabet. The left result is stored
once, reused for the recenterings, and copied to the final output. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
variable {M N : ℕ} {F : ℕ → ℕ → ℕ} {q : Kit (n+k) c u r}
  {p : Proc d t n c u r} {p' : Proc d t k c u r}

def Solves (p : Proc d t s c u r) (w : ℕ) (F : ℕ → ℕ → ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ)
    (z : Fin d → K) (a : Fin t → Chart s c u r K),
    Stage.Alphabet g b z → (∀ i, Ready g h z (a i)) →
    ∃ y, Meets (p.run (height g) (z,a)) y w (F b h) ∧
      (∀ j, y j ∈ Set.range z) ∧ ∀ i, Holds (a i) y

def fork (p : Proc d t n c u r) (p' : Proc d t k c u r) (q : Kit (n+k) c u r) :
    Proc d t (n+k) c u r :=
  let p₀ : Code (Input d t (n+k) c u r) (Point n) :=
    .seq (.pair .fst (.tab fun i =>
      .seq (atIdx .snd i) (crop c u r (Fin.castAdd k)))) p
  let p₁ : Code (Both (Input d t (n+k) c u r) (Point n)) (Point k) :=
    .seq (.pair (.seq .fst .fst) (.tab fun i =>
      .seq (.pair (atIdx (.seq .fst .snd) i) .snd) (rightCode q))) p'
  p₀.keep ((Code.pair .snd p₁).seq (paste .fst .snd id))

def forkW (t M N w : ℕ) := t*(43*(M*N)+4) + t*(47*(M*N)+w+4) + 4*N

theorem fork_ok (hn : 0 < N) (hnm : N ≤ M) (hs : n+k ≤ N)
    (hl : Fintype.card (Block n c) ≤ N) (hr : Fintype.card (Block k c) ≤ N)
    (hj : Fintype.card (Slot u r) ≤ M)
    (hp : Solves p l F) (hp' : Solves p' v F) (hq : Moves q w M P)
    (hF : ∀ b h, h+P.eval (b+h+M) ≤ F b h) :
    Solves (fork p p' q) (l+v+forkW t M N w) F := by
  intro K _ _ g b h z a hz ha
  let D := Input d t (n+k) c u r
  let x : D K := (z,a)
  let a₀ := fun i => slice (Fin.castAdd k) (a i)
  have ha₀ : ∀ i, Ready g h z (a₀ i) :=
    fun i => (ha i).slice (Fin.castAdd_injective n k)
  obtain ⟨y,hy,hyz,h₀⟩ := hp K g b h z a₀ hz ha₀
  have h₁ : Meets ((Code.fst : Code D (Point d)).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code D (Group t (n+k) c u r)).run (height g) x) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hm := Code.tab_meets fun i => seq_meets (atIdx_meets i h₂)
    (crop_ok (ha i).low hn hnm (by omega : n ≤ N) hl hj (Fin.castAdd k)).run
  rw [Fintype.card_fin] at hm
  have hv := seq_meets (pair_meets h₁ hm) hy
  let a₁ := fun i => rightChart (a i) y
  have ht (i) := right_ok hn hnm hs hr hj hq hz (ha i) hyz (h₀ i)
  obtain ⟨y',hy',hyz',h₀'⟩ := hp' K g b h z a₁ hz (fun i => (ht i).2)
  let E := Both D (Point n)
  have h₃ : Meets ((.seq .fst .fst : Code E (Point d)).run (height g) (x,y)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((.seq .fst .snd : Code E (Group t (n+k) c u r)).run
      (height g) (x,y)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((Code.snd : Code E (Point n)).run (height g) (x,y)) y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hm' := Code.tab_meets fun i => seq_meets (pair_meets (atIdx_meets i h₄) h₅) (ht i).1
  rw [Fintype.card_fin] at hm'
  have hv' := seq_meets (pair_meets h₃ hm') hy'
  have hx : Meets ((Code.fst : Code (Both (Point n) (Point k)) _).run
      (height g) (y,y')) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx' : Meets ((Code.snd : Code (Both (Point n) (Point k)) _).run
      (height g) (y,y')) y' 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := keep_meets hv (seq_meets (pair_meets h₅ hv') (paste_ok hx hx' id))
  refine ⟨Fin.append y y',hw.weaken ?_ ?_,?_,fun i => combine (h₀ i) (h₀' i)⟩
  · unfold forkW
    ring_nf
    omega
  · have := hF b h; omega
  · intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hyz i
    | right i => rw [Fin.append_right]; exact hyz' i

end Rank2.Merge
