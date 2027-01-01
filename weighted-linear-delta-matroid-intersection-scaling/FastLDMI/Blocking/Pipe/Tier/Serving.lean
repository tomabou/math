import FastLDMI.Blocking.Pipe.Tier.TransportProof

/-! Charged deterministic task for the compressed and dyadic ranges. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Epoch
namespace Mounted
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {π : Plan} {θ : MM.Kernels} {X : Curve.Schedule}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}

open Scaling Schedule

def task (z : Format.Kit) (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  fun input out time =>
    let G := input.2.2
    let x := Schedule.slots z n G
    let d := Schedule.size z n G
    let π := (plan E x d G).value
    ∃ t, Transport tt ll s H z.kernels π x (Schedule.height z n)
      (Format.balanced z (Schedule.pad n) (64*G))
      input.1 input.2.1 G out t ∧ time = prep z E n G + t

def catalog (z : Format.Kit) (E : MM.Seed) : Compressed.Catalog := ⟨task z E⟩

theorem det (z : Format.Kit) (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Task.Deterministic (task z E (K:=K) tt ll n s H) := by
  rintro input u v m n ⟨j,t,rfl⟩ ⟨l,q,rfl⟩
  obtain ⟨rfl,rfl⟩ := t.unique q
  exact ⟨rfl,rfl⟩

theorem served (h : 0 < ε) (z : Format.Kit) (E : MM.Seed) (v : Format.suitable ε z.depth)
    (a : Supply z E C L)
    (tt : Axis T) (ll : Axis (Axes T I)) (live : Finset T)
    (a₀ : Compressed.Shape s H) (u : Useful n G H.card) (alt : Alt (rearrange s B))
    (clean : ∀ d, Reg (rearrange s B) (axes ∅ d) → d = ∅)
    (g : 0 < G) (l : G ≤ n) (y : 1+Fintype.card T + 2*Fintype.card (Axes T I) ≤ n)
    (m₀ : n ≤ m^2) (w₀ : G ≤ w^2) :
    ∃ S U i, Task.Under (task z E tt ll n s H) (rearrange s B,live,G) (S,U)
      (budget (fee (Schedule.constant z.depth C L ε) ε n) n m w (due s H U).card) ∧
      Arms.Query.Selected (rearrange s B) live G S U i := by
  have p : 2*ll.len+tt.len+1 ≤ n := by rw [tt.length_eq,ll.length_eq];omega
  obtain ⟨y₀,l₀⟩ := method a g l u
  obtain ⟨S,U,i,t,j,f,e,q,c⟩ := transport_spec (tt:=tt) (ll:=ll) y₀
    (Schedule.last a p m₀ g w₀) (Schedule.board a p g) l₀ live a₀ alt clean
  exact ⟨S,U,i,⟨prep z E n G+t,⟨t,f,rfl⟩,(Nat.add_le_add_left c _).trans
    (Schedule.total h v a g l m₀ w₀ e.cap q)⟩,e⟩

end Mounted
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
