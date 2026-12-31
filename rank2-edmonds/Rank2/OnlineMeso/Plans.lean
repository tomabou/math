import Rank2.OnlineMeso.Reset
import Rank2.Auto.Choice

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}


open Reset
abbrev Runs (f : Plan) (c a : ℕ) := ∀ d n p m, EC (f d n p m) (meter c m) a
abbrev OnSize (f : Plan) (l c a : ℕ) :=
  ∀ d n p m, Stage.Size d n p m l → EC (f d n p m) (meter c m) a

private instance : Decidable (Stage.Size d n p m l) := by
  unfold Stage.Size
  infer_instance

noncomputable def restrict (f : Plan) (l : ℕ) : Plan :=
  fun d n p m => if _h : Stage.Size d n p m l then f d n p m else hold

variable {f g : Plan} {x y z₀ : ℕ → ℕ}

theorem restricted (hs : Stage.Size d n p m l) :
    restrict f l d n p m = f d n p m := by rw [restrict,dite_eq_left hs]

@[macro_inline] def restrictEC (e : OnSize f l c a) :
    Runs (restrict f l) c (max a 5+1) :=
  fun d n p m => EC.branchD (fun h => e d n p m h) (fun _ => holdEC)

noncomputable def thenDo (f g : Plan) : Plan := fun d n p m =>
  (f d n p m).chain (g d n p m)

@[macro_inline] def thenRun (e : Runs f c a) (t : Runs g C b) :
    Runs (thenDo f g) (max c C) (a+b+32) :=
  fun d n p m => sequence
    ((e d n p m).mono (Nat.mul_le_mul_right _ (le_max_left ..)) le_rfl)
    ((t d n p m).mono (Nat.mul_le_mul_right _ (le_max_right ..)) le_rfl)

theorem thenRate (ha : Rated f x y ε) (hb : Rated g y z₀ ε) :
    Rated (thenDo f g) x z₀ ε := by
  obtain ⟨u,D,P,hD,hp⟩ := ha
  obtain ⟨v,E,Q,hE,hq⟩ := hb
  refine ⟨max u v,D+E,Stage.combined P Q,by positivity,?_⟩
  intro d n p m hs
  obtain ⟨w,ha,hw⟩ := hp d n p m
    ⟨hs.1,hs.2.1,(Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs.2.2⟩
  obtain ⟨t,hb,ht⟩ := hq d n p m
    ⟨hs.1,hs.2.1,(Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs.2.2⟩
  refine ⟨_,ha.chain hb,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hw ht

theorem meter_bound (c d n p m : ℕ) :
    meter c m ≤ (2*c)*limit (d+n+p+m) := by
  have h₁ := limit_increment m
  have h₂ := limit_mono (Nat.le_add_left m (d+n+p))
  have h₃ : 2 ≤ limit (d+n+p+m) := by unfold limit;omega
  rw [meter,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (by omega)

@[macro_inline] def bounded (e : Runs f c a) : BoundedExec f (2*c) a :=
  fun d n p m => (e d n p m).mono (meter_bound c d n p m) le_rfl

end Rank2.OnlineMeso
