import FastLDMI.Blocking.Pipe.Wide.Transport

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

theorem transport_spec (sw : BandInput.Swift.Available ω) (a : Budget edge θ C)
    (bal : Curve.Balanced edge.area)
    (u : LastRule (actual edge.area) θ K (min G (2*ll.len+tt.len+1)) L)
    (b : Boarding.Room edge.area (2*ll.len+tt.len) k G)
    (live : Finset T) (y₀ : Compressed.Shape s H) (h : Alt (rearrange s B))
    (w : ∀ U, Reg (rearrange s B) (axes ∅ U) → U = ∅) :
    ∃ S U g t j,
      Transport tt ll s H θ ω edge.tools k bal (rearrange s B) live G (S,U) t ∧
      Arms.Query.Selected (rearrange s B) live G S U g ∧
      j ≤ 2*g+10*(due s H U).card ∧ t ≤ 2000*(edge.area.capacity+1)^2 + executionFee edge C k L j := by
  let o := (makeBoard tt ll b.limit).value
  have y : Boarding.Room edge.area o.num k G := b
  have env := Epoch.Mounted.sound ll edge.area o live y₀ h
  obtain ⟨F,D,g,t,e,q,z⟩ := execute_spec sw env a bal u (y.valid live h w)
  change Response anchor (o.pad (rearrange s B)) (o.terms live) (o.pairs univ)
    (min G (o.num+1)) F D g at q
  obtain ⟨S,U,rfl,rfl,v⟩ := o.decode_response q
  let F := o.terms S ∪ o.pairs U
  have e₀ : Transport tt ll s H θ ω edge.tools k bal (rearrange s B) live G (o.unload tt ll F).value
      (Epoch.Mounted.start tt ll b.limit o s H (rearrange s B) live F t) :=
    .run rfl (o.load_spec (rearrange s B) live).1 (by rw [(register_spec ..).1];exact e)
  rw [(o.unload_spec ..).1] at e₀
  have j := o.decoded S U
  unfold F at e₀
  rw [j.1,j.2] at e₀
  obtain ⟨p,v₀⟩ := endpoint ll o y₀ h v.reg
  rw [v.gain] at p
  refine ⟨S,U,g,_,_,e₀,v,?_,(Epoch.Mounted.start_price b.limit o s H _ _ _).trans (Nat.add_le_add_left z _)⟩
  simp only [Wide.width,Epoch.Mounted.source]
  omega

end Mounted

end
end FastLDMI.Blocking.Tree.Tier.Wide
