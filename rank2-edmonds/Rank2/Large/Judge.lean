import Rank2.Large.Side
import Rank2.Large.PutMask
import Rank2.Large.Assess

/-! The active and inactive branches of one local examination.
All state metadata decisions occur as charged branch tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Polynomial Scheme

variable {d m a b h l n N w H D f r : ℕ} {P : ℕ[X]}
  {K J I T : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T] [DecidableEq T]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {G : Finset (Fin m)} {C Z : Matrix (Line m) (Line m) K}
  {L : Matrix I (Line m) K} {i : Fin m} {A : Matrix (Line G.card) T K} {t : T → Option (Fin m)}

abbrev MarkedTask (d m v : ℕ) (I T : Type) :=
  Both (Review.Task d v I T) (PutMask.Map (Fin m))

def judge (q : Tester d m r P) (u : Scheme n w H D) (i : Fin m)
    (G : Finset (Fin m)) (I T : Type) [Fintype I] [Online.Address I] [Fintype T] [Online.Address T] [DecidableEq T] :
    Flow (MarkedTask d m G.card I T) (Review.Output G.card) (Option I) :=
  .test (.atIdx .snd i) ((Review.run q u).pre .fst) (.exec (ident _) none)

def judgeH (P : ℕ[X]) (d b h n N H D : ℕ) :=
  Review.peak P d b h n N H D + roof n H D h 1

omit [Online.Address J] in
theorem Survey.judge_ok (h₀ : Survey a p e C Z L)
    (q : Tester d m r P) (u : Scheme n w H D)
    (hs : Reach.Structure) (hz : Stage.Alphabet g b z)
    (hg : G = p.group i) (hc : Sourced p G C e.rhs Z A t)
    (hl : Small g l (L*(axis K G)ᵀ)) (hm : Small g h (localM G C)) (ha : Small g h A)
    (hh : 2 ≤ l) (hℓ : l ≤ h) (hk : a*2 ≤ n) (hn : n ≤ N) (ht : Fintype.card T ≤ N)
    (hi : Fintype.card I ≤ f) :
    ∃ X o, Outcome g (freshBound n l) p i e C Z L G X o ∧
      Flow.Holds (judge q u i G I T) (height g) ((L*(axis K G)ᵀ,z,localM G C,A),PutMask.bits p.active) X o
        (Review.cost r n N f w + 3) (judgeH P d b h n N H D) := by
  let input : Review.Task d G.card I T K := (L*(axis K G)ᵀ,z,localM G C,A)
  let v : MarkedTask d m G.card I T K := (input,PutMask.bits p.active)
  have hi₀ : Meets ((Code.fst : Code (MarkedTask d m G.card I T) _).run (height g) v)
      input 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hi₁ : Meets ((Code.snd : Code (MarkedTask d m G.card I T) _).run (height g) v)
      (PutMask.bits p.active) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hf := PutMask.read_ok hi₁ i
  have h₁ : G.card*2 ≤ n := by
    rw [hg]; exact (Nat.mul_le_mul_right _ (h₀.valid.size i)).trans hk
  by_cases he : i ∈ p.active
  · have hm' : G.card ≤ m := (card_le_univ _).trans (Fintype.card_fin _).le
    have hv := h₀.separate.local_live (show G ⊆ p.active by
      rw [hg]; exact h₀.valid.saturated he)
    obtain ⟨X,o,hx,hr⟩ := Review.review_ok q u hs hz hm' hm ha hl hv hh hℓ h₁ hn ht hi
    exact ⟨X,o,h₀.assess hg he hc hx,Flow.Holds.weaken
      (Flow.test_yes (hf.yes he) (hr.pre hi₀)) (by omega) (by unfold judgeH; omega)⟩
  · have hI := ident_ok u g h (W₀ := MarkedTask d m G.card I T) v ((line_size G.card).le.trans h₁)
    exact ⟨1,none,h₀.skip hg he (by unfold freshBound; omega) g,Flow.Holds.weaken
      (Flow.test_no (hf.no he) (Flow.exec_spec hI.expr.1 none)) (by unfold Review.cost; omega)
        (by unfold judgeH; omega)⟩

end Rank2.Large
