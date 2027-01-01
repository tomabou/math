import FastLDMI.Blocking.Pipe.Wide.Catalog

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Mounted
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {ω : BandInput.Swift.Reader} {θ : MM.Kernels} {X : Tools}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}
variable {edge : Slots}


open Scaling

theorem served (sw : BandInput.Swift.Available ω) (h : 0 < ε)
    (y : Blueprint) (v : Format.suitable ε y.kit.depth) (a : y.Valid C L)
    (tt : Axis T) (ll : Axis (Axes T I)) (live : Finset T)
    (a₀ : Compressed.Shape s H) (u : G^40 ≤ n^7) (alt : Alt (rearrange s B))
    (clean : ∀ d, Reg (rearrange s B) (axes ∅ d) → d = ∅)
    (g : 0 < G) (l : G ≤ n) (y₀ : 1+Fintype.card T + 2*Fintype.card (Axes T I) ≤ n)
    (m₀ : n ≤ m^2) (w₀ : G ≤ w^2) :
    ∃ S U i, Task.Under (task ω y tt ll n s H) (rearrange s B,live,G) (S,U)
      (budget (fee (y.constant C L ε) ε n) n m w (due s H U).card) ∧
      Arms.Query.Selected (rearrange s B) live G S U i := by
  have p : 2*ll.len+tt.len+1 ≤ n := by rw [tt.length_eq,ll.length_eq];omega
  obtain ⟨S,U,i,t,j,f,e,q,c⟩ := transport_spec (tt:=tt) (ll:=ll) sw
    (Blueprint.wallet a n G) (y.balance n G) (Blueprint.final a u g l m₀ w₀)
    (y.room p g u) live a₀ alt clean
  exact ⟨S,U,i,⟨y.prep n G+t,⟨_,_,_,t,y.install_eq ..,f,rfl⟩,
    (Nat.add_le_add_left c _).trans (Blueprint.total a u g l m₀ w₀ h v e.cap q)⟩,e⟩

end Mounted

end
end FastLDMI.Blocking.Tree.Tier.Wide
