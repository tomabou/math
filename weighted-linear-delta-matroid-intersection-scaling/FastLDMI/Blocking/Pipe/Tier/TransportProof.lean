import FastLDMI.Blocking.Pipe.Tier.Transport

/-! Decode the exact selected pair mask and charge only its distinct heavy stars and untreated labels. -/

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

theorem transport_spec (a : Method d X θ C π H.card)
    (u : LastRule (actual d) θ K (min G (2*ll.len+tt.len+1)) L)
    (b : Boarding.Room d (2*ll.len+tt.len) k G)
    (l : Tolerable d (lengthCharge π H.card) G)
    (live : Finset T) (y₀ : Compressed.Shape s H) (h : Alt (rearrange s B))
    (w : ∀ U, Reg (rearrange s B) (axes ∅ U) → U = ∅) :
    ∃ S U g t j,
      Transport tt ll s H θ π X k a.budget.rates.shape (rearrange s B) live G (S,U) t ∧
      Arms.Query.Selected (rearrange s B) live G S U g ∧
      j ≤ 2*g+6*(due s H U).card ∧ t ≤ Schedule.expense d X C k L j := by
  let o := (makeBoard tt ll b.limit).value
  have y : Boarding.Room d o.num k G := b
  have env : Settings (source d o s H (rearrange s B) live) anchor (latch ll o s H) π o.num X θ C :=
    ⟨sound ll d o live y₀ h,a⟩
  obtain ⟨F,D,g,t,e,q,z⟩ := execute_spec env u (y.valid live h w) (l.mono (min_le_left ..))
  change Response anchor (o.pad (rearrange s B)) (o.terms live) (o.pairs univ)
    (min G (o.num+1)) F D g at q
  obtain ⟨S,U,rfl,rfl,v⟩ := o.decode_response q
  let F := o.terms S ∪ o.pairs U
  have e₀ : Transport tt ll s H θ π X k a.budget.rates.shape (rearrange s B) live G (o.unload tt ll F).value
      (start tt ll b.limit o s H (rearrange s B) live F t) :=
    .run rfl (o.load_spec (rearrange s B) live).1 (by rw [(register_spec ..).1];exact e)
  rw [(o.unload_spec ..).1] at e₀
  have j := o.decoded S U
  unfold F at e₀
  rw [j.1,j.2] at e₀
  have p := (endpoint ll o y₀ h v.reg).1
  rw [v.gain] at p
  refine ⟨S,U,g,_,_,e₀,v,p,?_⟩
  exact (start_price b.limit o s H _ _ _).trans (Nat.add_le_add_left z _)

end Mounted
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
