import FastLDMI.Global.Finder.RunDurable
import FastLDMI.Global.Sprint.Service

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

variable [DecidableEq K]

open FastLDMI.Global.Finder.Path (path Loss path_advance)

open Numeric.Dynamic
variable {data : LDMI.Check.Data T I} {l : List W}

def Preserves (p : HighMove T I K W) (data : LDMI.Check.Data T I)
    (order : List W) :=
  ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G P a},
    Numeric.Valid A α B y → Base B D y U → FullTable y U G →
    Query data B y P false (some 1) →
    B.Width y.chart P false (B.limit (some 1) order) a →
    ∀ {z n}, p.task (scene B D (Panel.display y (Panel.ordinary y U)) α P,G,a) z n →
      ∀ i, Loss 4 (path univ U i) (path univ z.1.1 i)

theorem preserves (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (f : Flight.Fleet β ε γ) (u : 0 < v.len) (r : v.len ≤ N)
    (all : ∀ w, w ∈ l) :
    Preserves (hardware (K:=K) t a v i β) data l := by
  intro A₀ α B D y U G P δ h z table query width s n w
  obtain ⟨_,_,_,j,_⟩ := query.chosen
  obtain ⟨e,b⟩ := unit width
  have p := run_durable f u r t a (setup h z) table z.clipped e
    (width.legal all j.independent) b
  have eq := w.1.trans (execute_val (B:=B) (y₀:=y) (D:=D) (U:=U) (G:=G)
    (α:=α) (P:=P) (δ:=δ) t a v i β)
  rw [eq]
  exact p

end
end FastLDMI.Global.Sprint
