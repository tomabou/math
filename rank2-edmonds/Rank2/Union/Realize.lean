import Rank2.Union.Locate
import Rank2.Index.Right

/-! Converting a matrix spanning an equation-defined subspace to its
normalized equations. No work proportional to the field size. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}
open Large Large.Flow
variable {A B : Wire} {x : A K} {t : K → ℕ}

variable {p : Fin n → K} {f : Fin n → Fin n} {i j : Line m}
local notation "T" => Line m

variable [Fintype I] {M : Matrix I (Line m) K}
    {goal : (Line m → K) → Prop}

abbrev Basis (d m : ℕ) (I : Type) := Both (Point d) (Mat I (Line m))
def coerce (e : T ≃ Fin n) (I : Type) [Fintype I] (d : ℕ) :
    Code (Basis d m I) (Main d n I) :=
  .pair .fst (.matrix fun i j => get .snd j (e.symm i))

def realize (e : T ≃ Fin n) (I : Type) [Fintype I] [Online.Address I] (a : Fast.Labels d n) :
    Flow (Basis d m I) (Flat.Weights m) (Route m) :=
  (exec (.seq (coerce e I d) (classify a I)) ()).bind fun _ => locateAll e

def fee (m k w : ℕ) := matCost (2*m) k 4 + classCost (2*m) k w + 2*m*(19+2*m*24)

theorem realize_ok [Online.Address I] (e : T ≃ Fin (2*m)) {a : Fast.Labels d (2*m)}
    (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z) (hh : 2 ≤ h)
    (hm : Low g h (Mat I T) M) (he : Presents goal M) (hc : Closed goal) :
    ∃ F : Flat m K, F.Valid ∧ (∀ v, F.In v ↔ goal v) ∧
      (∀ i, height g (F.wt i) ≤ h+h+3) ∧
      Holds (realize e I a) (height g) (z,M) F.wt F.toRoute
        (fee m (Fintype.card I) w) (bump P (2*m) h) := by
  have hs : Cost g (.snd : Code (Basis d m I) (Mat I T)) (z,M) M 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hm⟩
  have ht : Cost g (.fst : Code (Basis d m I) (Point d)) (z,M) z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have hu := Cost.matrix (M:=Mᵀ.submatrix e.symm id) (fun i j => hs.cell j (e.symm i))
  rw [Fintype.card_fin] at hu
  obtain ⟨p,f,h₁,h₂,h₃⟩ := classify_ok (D:=Mᵀ.submatrix e.symm id) ha hz hu.low hh
  have hx := exec_spec ((ht.pair hu).seq h₁).run ()
  have hp := active_picks e p f
  have hv := valid_of_picks (piv:=p ∘ e) hp (active_live e p f)
  refine ⟨_,hv,fun _ => normalize_iff hp (active_live e p f) (on_shape e h₂) he hc,?_,?_⟩
  · intro i
    obtain ⟨_,hl⟩ := Rank2.Fits.of_height (h₃ (e i))
    obtain ⟨_,hr⟩ := Rank2.Fits.of_height (h₃ (e ((plan (active e p f)).root i)))
    obtain ⟨_,hd⟩ := hl.div hr
    exact hd.height_le.trans (by omega)
  · exact (hx.bind (f:=fun _ => locateAll e) (locateAll_ok e h₃ f)).weaken
      (by simp only [fee,Nat.zero_add];exact le_rfl) (by unfold bump; omega)
end Rank2.Keys
