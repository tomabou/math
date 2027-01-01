import FastLDMI.Window.Tiles.Matrix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {U : Type} {Y : Matrix V V K}

def overlay (v : Axis V) (C : Finset V) (x y : V → U) : Result (V → U) :=
  tab v fun i => ⟨if i ∈ C then y i else x i,steps [
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

theorem overlay_at (x y : V → U) :
    (overlay v C x y).value i = if i ∈ C then y i else x i := rfl

theorem overlay_cost (v : Axis V) (C : Finset V) (x y : V → U) :
    (overlay v C x y).cost ≤ 4+25*v.len :=
  tab_le v (n:=20) (fun _ => le_rfl)

def weld (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K)
    (c : Session.Capsule (Fin k) K) : Result (Store V K) :=
  let m := overlay v C x.m y.m
  let q := overlay v C x.q y.q
  let a := overlay v C x.nodes y.nodes
  let B := matrix v b h e g C x.B y.B c
  ⟨⟨⟨m.value,q.value,B.value⟩,a.value⟩,m.cost+q.cost+a.cost+B.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

theorem weld_cost (u : Flight.Action A κ c) (p : k = C.card)
    (t : v.len+1 ≤ N) (o : k+1 ≤ N) :
    (weld v b h e g C x y c).cost ≤ 500*N*(k+1)+(v.len/k+1)*κ := by
  have w := matrix_cost (b:=b) (h:=h) (e:=e) (g:=g) (B:=x.B) (Y:=y.B) u p t o
  have u₀ := overlay_cost v C x.m y.m
  have u₁ := overlay_cost v C x.q y.q
  have u₂ := overlay_cost v C x.nodes y.nodes
  change (overlay v C x.m y.m).cost+(overlay v C x.q y.q).cost+
    (overlay v C x.nodes y.nodes).cost+(matrix v b h e g C x.B y.B c).cost+50 ≤ _
  ring_nf at w ⊢
  omega

theorem matrix_in (p : i ∈ C) (r : j ∈ C) :
    (matrix v b h e g C B Y c).value i j = Y i j := by
  rw [matrix]
  dsimp only
  rw [merge_in p,if_pos r]

theorem matrix_apart (q : Zone (· ∈ C) e g) (p : i ∉ C) (r : j ∉ C) :
    (matrix v b h e g C B Y c).value i j = B i j := by
  rw [matrix]
  dsimp only
  rw [merge_out q p,if_neg r]

theorem welded (u : Flight.Action A κ c) (q : Zone (· ∈ C) e g) (w : IsUnit A.det)
    (s : Alt x.B) :
    Welded (· ∈ C) x y (weld v b h e g C x y c).value (implant (· ∈ C) g A) := by
  refine ⟨?_,?_,fun i j p l => matrix_in p l,fun i j p l => matrix_apart q p l,
    fun i j t => matrix_mixed u q w s t⟩
  · exact fun i p => ⟨if_pos p,if_pos p,if_pos p⟩
  · exact fun i p => ⟨if_neg p,if_neg p,if_neg p⟩

end Tiles

end
end FastLDMI.Gliding
