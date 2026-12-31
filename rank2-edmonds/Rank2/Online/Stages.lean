import Rank2.Online.Program
import Rank2.Online.Storage
import Rank2.Stage
import Rank2.Merge.Contract

/-! Fixed procedures for all input shapes. The source plans are proof
indices. Execution and work are taken from their online evaluators. -/
set_option autoImplicit false
namespace Rank2.Online
open Polynomial

abbrev Plan := ∀ (d n p m : ℕ), Stage d n p m
abbrev Executes (f : Plan) (c a : ℕ) := ∀ d n p m, EC (f d n p m) c a

abbrev BoundedExec (f : Plan) (c a : ℕ) :=
  ∀ d n p m, EC (f d n p m) (c*limit (d+n+p+m)) a

def Rated (f : Plan) (input output : ℕ → ℕ) (e : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (H : ℕ[X]), 0 < D ∧
    ∀ d n p m : ℕ, Stage.Size d n p m c → ∃ w,
      Stage.Achieves (f d n p m) (input m) (output m) w H ∧ (w:ℝ) ≤ D*(width m:ℝ)^e

abbrev Warm (f : Plan) (ε : ℝ) := Rated f (fun _ => 2) (fun _ => 0) (5/2+ε)
abbrev Batch (f : Plan) (ε : ℝ) :=
  ∃ B, Rated f (fun m => 2*m) (Stage.slack (199/200) B) (599/200+ε)

end Rank2.Online

namespace Rank2.OnlineMerge
open Polynomial Online
abbrev Align := ∀ (d s u : ℕ), Merge.Many d s 2 u
abbrev ManyEC (f : Align) := ∀ d s u, EC (f d s u) 8192 128
def Many (f : Align) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d s u : ℕ,
    l*width u ≤ d → ∃ w, Merge.Aligns (f d s u) w P ∧
      (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(9/4+ε)

abbrev Fuse := ∀ (d s u : ℕ), Merge.Pair d s 2 u 3
abbrev PairEC (f : Fuse) := ∀ d s u, EC (f d s u) 8192 128
def Pair (f : Fuse) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d s u : ℕ,
    l*width u ≤ d → s ≤ u → ∃ w, Merge.Merges (f d s u) w P ∧
      (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(5/4+ε)
end Rank2.OnlineMerge
