import NR15.Root.MdPopExact
import NR15.Root.MdFolioRecord
import NR15.Tier.CoStorm
import NR15.Flag.RTEcho
import NR15.Tier.BzStorm
import NR15.Tier.ZaEcho
import NR15.Root.MdVisible
import NR15.Marks.Moved
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
noncomputable section
namespace NR15.Root.Cargo.Audition
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Skew NR53.Branched NR53.Wedge.Spin.Deferred.Nested
open NR15.Flag.RT NR15.Tier.Track NR15.Height
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {i j : Fin n} {d r o t : ℕ} {S : Selection r} {X₁ J : Selection d}
    {p q s π : Fin n → ℤ} {b : Bool}
    {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {B E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ρ : Fin n → Fin n} {L Δ : Set (Fin n)} {leg : Layout d S n}
    {R : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop} {chk : Check F (Fin n)}
    {X Y : List (Fin n)}



open NR53.Branched.Restart NR53.Repair.Actual.Middle.Veil.Pinnacle
variable {g : Part F n}


theorem scanned (u : g.Echo gate Δ) (v : g.Valid) (st : Weave.Strong g.shape)
    (down : ∀ L U, L ⊆ U → gate U → gate L) :
    Arc.Gated g.chart g.fees (topForm g.edge g.op) (One Δ) Δ gate := by
  have h := (Needles.straight v.tape st.ripe v.length).1
  have fit := v.tape.clean.build.surface v.openAt
  intro k m t
  refine heard_archive u (fun _ _ _ _ _ _ _ _ _ a => a.1) ?_ h fit v.length k m
    (Set.Subset.refl _)
  intro l L π' p' s l' j z B a e
  refine Audible.from_echo (S:=Δ) (R:=One Δ) (a.2 (down _ _ e t))
    (fun _ _ x => x) (fun _ _ _ _ _ x => x) ?_
  rintro ⟨i,y,x⟩
  exact ⟨i,x,y⟩

theorem restored
    (h : Arc.Gated g.chart g.fees (topForm g.edge g.op) (One (NR15.Marks.axes leg X₁ J))
      (NR15.Marks.axes leg X₁ J) gate)
    (v : g.Valid) (st : Weave.Strong g.shape)
    (u : g.shape.full.Pairs (mates leg)) (free : ∀ L, gate L → Disjoint L g.shape.hidden) :
    g.Echo gate (NR15.Marks.axes leg X₁ J) := by
  have t := h.tape (Needles.straight v.tape st.ripe v.length).1 v.tape
    (v.tape.clean.build.surface v.openAt)
  exact resonant_upper t u (closed leg X₁ J) free

end NR15.Root.Cargo.Audition
