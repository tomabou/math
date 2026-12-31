import Rank2.Fast.Window

/-! Constructing the product of the reversed linear factors of a set of
evaluation nodes. Multiplicities are allowed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def factors (x : Fin n → K) (i : Fin n) (j : Fin 2) : K :=
  if j.val = 0 then 1 else 0-x i

theorem factors_pr (x : Fin n → K) : pr (factors x) = kernel x := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [poly,factors,Fin.sum_univ_two,line,sub_eq_add_neg]

def factorsCode (n : ℕ) : Code (Point n) (Table (Fin n) (Point 2)) :=
  .tab fun i => .tab fun j =>
    if j.val = 0 then .lit true else .sub (.lit false) (atIdx .arg i)

def make (p : Tree d 2 n) : Code (SeriesIn d n) (Point (2*n)) :=
  (.pair .fst (.seq .snd (factorsCode n)) : Code (SeriesIn d n) _).seq p

def nodeH (n h : ℕ) := treeH 2 n (h+5)

theorem nodeH_mono {n' : ℕ} (hn : n ≤ n') (h : ℕ) : nodeH n h ≤ nodeH n' h :=
  treeH_mono _ hn le_rfl

def nodeBits (P : ℕ[X]) (b n h : ℕ) := treeBits P b 2 n (h+5) + h+5

variable [DecidableEq K] {z : Fin d → K} {x : Fin n → K}

theorem factor_code (hx : Stage.Bounded g h x) :
    Meets ((factorsCode n).run (height g) x) (factors x) (n*14) (h+5) ∧
      ∀ i j, height g (factors x i j) ≤ h+5 := by
  have he (i : Fin n) (j : Fin 2) : Cell g
      (if j.val = 0 then .lit true else .sub (.lit false) (atIdx .arg i))
      (A := Point n) x (factors x i j) 4 (h+5) := by
    have h₁ : Cell g (atIdx .arg i) (A := Point n) x (x i) 2 h :=
      ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx i⟩
    unfold factors
    split
    · exact (Cell.one _ _).relax (by decide) (by omega)
    · exact ((Cell.zero _ _).sub h₁).relax le_rfl (by omega)
  have hr := Code.tab_meets fun i => (Cell.vector (he i)).1
  rw [Fintype.card_fin] at hr
  exact ⟨hr,fun i j => (he i j).2⟩

theorem make_ok {p : Tree d 2 n} (hp : Builds p w P) (hn : Dyad n)
    (hz : Stage.Alphabet g b z) (hx : Stage.Bounded g h x) :
    Meets ((make p).run (height g) (z,x)) (vec (2*n) (kernel x)) (n*14+w) (nodeBits P b n h) ∧
      Packed g (nodeH n h) (kernel x) := by
  rw [← factors_pr]
  obtain ⟨ha,hf⟩ := factor_code hx
  have h₁ : Meets ((Code.fst : Code (SeriesIn d n) _).run (height g) (z,x)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (SeriesIn d n) _).run (height g) (z,x)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨(seq_meets (pair_meets h₁ (seq_meets h₂ ha)) (hp K g _ _ z _ hz hf)).weaken
    (by omega) (by unfold nodeBits; omega),pr_packed hn _ hf⟩

end Rank2.Fast

