import Rank2.Forest.Landed
import Rank2.Forest.Evaluate
import Rank2.Internal.Sample

/-!
# Two-site displacement oracle built from scalar syntax
The four-dimensional inverse uses explicit cofactors. A trial
exposes both its regularity flag and entries of the translated table.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Frag Circuit Transfer Pencil Run Code

abbrev Mat₄ := Mat (Line 2) (Line 2)
abbrev In := Both (Point 2) Mat₄
abbrev Out := Both Flag Mat₄

def core : Form In (Line 2) (Line 2) := Code.get .snd
def delta : Form In (Line 2) (Line 2) := scaleF .fst
def moving := Frag.minus Frag.identity (times core delta)
def evaluate : Code In Out :=
  .pair (Frag.opposite (.isZero (determinant moving))) (.matrix (times delta (Frag.inverse moving)))

variable {K : Type} [Field K] [DecidableEq K] {C : Mid 2 K} {u : Fin 2 → K}

theorem ev_core : ev core (u,C) = C := by
  ext i j
  simp [core,ev]

theorem ev_moving : ev moving (u,C) = 1-C*scales u := by
  rw [moving,ev_minus,ev_identity,ev_times,ev_core,delta,ev_scaleF]; rfl

theorem ev_eval :
    ∃ f : Bool, val evaluate (u,C) = (f,res C (scales u)) ∧
      (f = true ↔ regular C (scales u)) := by
  rw [evaluate,val_pair]
  refine ⟨val (Frag.opposite (.isZero (determinant moving))) (u,C),?_,?_⟩
  · rw [val_matrix]
    congr 1
    change ev (times delta (Frag.inverse moving)) (u,C) = _
    rw [ev_times,ev_inverse,ev_moving,delta,ev_scaleF]
    rfl
  · rw [val_opposite,val_isZero,decide_eq_true_eq,val_determinant,ev_moving,regular,
      Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

variable {A : Wire} {m w h n : ℕ} {J T : Type} {g : Gauge K} {x : A K}
    {P : Palette m J T K} {q : Reader A (Key m J T)} {σ : Fin 2 → Fin m}
    {t : Fin 2 → Code A Scalar}

def sample (q : Reader A (Key m J T)) (σ : Fin 2 → Fin m) (t : Fin 2 → Code A Scalar) :
    Code A Out :=
  .seq (.pair (.tab t) (.matrix fun i j => q (.core (atLine σ i) (atLine σ j)))) evaluate

def trialW (w : ℕ) := 2*(w+2) + matCost 4 4 w + cap evaluate
def trialH (h : ℕ) := max h (cap evaluate*(h+1))

theorem sample_ok (hq : Supplies g q x P.read w h)
    (ht : ∀ i, Gives g (t i) x (u i) w h) (σ : Fin 2 → Fin m) :
    ∃ f : Bool, Cost g (sample q σ t) x (f,res (subB σ P.C) (scales u)) (trialW w) (trialH h) ∧
      (f = true ↔ regular (subB σ P.C) (scales u)) := by
  have hu : Cost g (.tab t) x u (2*(w+2)) h := by
    simpa only [Fintype.card_fin] using Cost.table (fun i =>
      show Cost g (t i) x (u i) w h from ⟨(ht i).meets,(ht i).small⟩)
  have hc : Delivers g (fun i j => q (.core (atLine σ i) (atLine σ j))) x (subB σ P.C) w h :=
    fun i j => hq _
  have hb : Cost g (.matrix fun i j => q (.core (atLine σ i) (atLine σ j))) x
      (subB σ P.C) (matCost 4 4 w) h := by
    have he := hc.pack
    simp only [Line,Fintype.card_prod,Fintype.card_fin] at he
    exact ⟨he,hc.small⟩
  obtain ⟨f,hf,hr⟩ := ev_eval (C := subB σ P.C) (u := u)
  have he := (hu.pair hb).fixed evaluate
  rw [hf,max_self] at he
  exact ⟨f,he,hr⟩

end Rank2.Forest.Micro
