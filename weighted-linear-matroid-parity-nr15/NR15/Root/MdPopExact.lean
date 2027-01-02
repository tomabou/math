import NR15.Root.MdPopSound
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



theorem resonant_lower (h : Spin.Kept (Arc.Restricted gate (One Δ) Δ chk) b o α π p s P B)
    (u : α.Pairs R) (cl : ∀ i j, R i j → (i ∈ Δ ↔ j ∈ Δ)) :
    Spin.Kept (Resonant gate Δ chk) b o α π p s P B := by
  induction h with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d x y => exact .merge (x u.1) (y u.2) d
  | @raise m α π p s P B l i z hv A child pos held allow legal off cross small bound all entry ih =>
    refine .raise (ih u) pos held allow legal off cross small bound all ⟨entry.1,fun t => ?_⟩
    have h := (Spin.Kept.raise (h:=hv) child pos held allow legal off cross small bound all entry).clean.built
    obtain ⟨X,g,x⟩ := pick (α:=α) u cl
    obtain ⟨y,v⟩ := (h.reads (weight π X) (weight s X)
      (NR15.Height.raw (B.trans (liftAt A i z hv)) X)).mpr ⟨_,.high g,rfl,rfl,rfl⟩
    exact audible_echo (s:=s) (entry.2 t) (h.distinct (.high g)) x ⟨y,(h.good.sound.bound v).1⟩
  | adjust _ f e a => exact .adjust (a u) f e

theorem resonant_upper (h : Upper.Kept (Arc.Restricted gate (One Δ) Δ chk) b o c ρ π p s P B)
    (u : c.full.Pairs R) (cl : ∀ i j, R i j → (i ∈ Δ ↔ j ∈ Δ))
    (free : ∀ L, gate L → Disjoint L c.hidden) :
    Upper.Kept (Resonant gate Δ chk) b o c ρ π p s P B := by
  induction h with
  | real m => exact .real (resonant_lower m u cl)
  | cut d h n v a => exact .cut d h n v a
  | merge _ _ d x y =>
    exact .merge (x u.1 (fun _ t => (free _ t).mono_right (fun _ a => .inl a)))
      (y u.2 (fun _ t => (free _ t).mono_right (fun _ a => .inr a))) d
  | @raise m c ρ π p s P B l i z hv A child pos held allow legal off cross small bound all entry ih =>
    refine .raise (ih u free) pos held allow legal off cross small bound all ⟨entry.1,fun t => ?_⟩
    have h := (Upper.Kept.raise (h:=hv) child pos held allow legal off cross small bound all entry).clean.build
    obtain ⟨X,g,x⟩ := select (ρ:=ρ) (c:=c) u cl (free _ t)
    obtain ⟨y,v⟩ := (h.reads (weight π X) (weight s X)
      (NR15.Height.raw (B.trans (liftAt A i z hv)) X)).mpr ⟨_,.high g,rfl,rfl,rfl⟩
    exact audible_echo (s:=s) (entry.2 t) (h.distinct (.high g)) x ⟨y,(h.good.sound.bound v).1⟩
  | adjust _ f e a => exact .adjust (a u free) f e

end NR15.Root.Cargo.Audition
