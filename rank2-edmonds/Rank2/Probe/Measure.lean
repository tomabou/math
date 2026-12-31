import Rank2.Probe.Bound

/-! One call yields all the short outgoing tests in the original
coordinates. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}

def measure (s : Layout m q) (θ : T → Bool) (f : Square.Routine d q 1) :
    Flow (Seed d m) (fun _ : Route q => Flat.Weights q) :=
  (Flow.after (gather s θ d) (Square.run f (Memory.empty q 1))).bind
    (fun i => Flow.send i.2 .snd)

def Checked (g : Gauge K) (h : ℕ) (s : Layout m q) (B : Mid m K)
    (a : T → K) (D₀ : ℝ) (C : Route q) (v : Flat.Weights q K) (r : ℝ) :=
  Correct s B a ⟨C,v⟩ ∧ (∀ i, height g (v i) ≤ h) ∧ r ≤ price D₀ q

theorem measure_ok (hf : Square.Certified f₀ D₀ (1/2) P₀) (s : Layout m q)
    (θ : T → Bool) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) :
    Pays g (measure s θ f₀) (z,B,u)
      (Checked g (P₀.eval (h+d+q)) s B (chooseRow θ u) D₀)
      (max h (P₀.eval (h+d+q))) := by
  have hn := gather_ok s θ hh hz hb hu
  have ha := hf.pays hz hn.low.2.1 hn.low.2.2.1 (initial hh)
  apply (ha.after hn.run).bind_same
  rintro ⟨Y,C⟩ ⟨⟨x,v⟩,r⟩ _ ⟨_,⟨hp,he⟩,rfl⟩
  dsimp only at hp he
  subst_vars
  have hc : Correct s B (chooseRow θ u) ⟨C,r⟩ := by
    refine ⟨hp.valid,fun a => ?_⟩
    rw [transpose,column]
    exact (hp.exact a).trans single_iff
  have ht : Meets ((.snd : Code (Square.Answer q 1) (Flat.Weights q)).run
      (height g) ((x,v),r)) r 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact Pays.ret (i:=C) ht ⟨hc,hp.height,by simpa using burn hf.1 (Memory.empty q 1) Y⟩

end Lens
end Rank2.Local

