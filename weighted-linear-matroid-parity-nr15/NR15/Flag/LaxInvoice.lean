import NR15.Flag.LaxWide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


open NR15.Filtered NR15.Root.Slice NR15.Root.Needles
open Spin.Deferred.Nested Spin.Deferred.Nested.Cut
variable {m : Menu n} {J K : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}
    {N H a : ℕ} {lit : Mem Bool}
    {x : Tableau F} {ρ ψ : Fin n → Fin n}



open NR15.Flag.Lax

private theorem align_decision (p : ℕ → Prop) (d e : DecidablePred p) (n : ℕ) :
    @Finset.filter _ p d (range n) = @Finset.filter _ p e (range n) := by
  rw [Subsingleton.elim d e]

theorem raw_rows (a : Charted n κ χ z) (b : Charted n η χ₁ z) :
    Nonempty (Rows n κ η) := by
  have u (k) (h : k < κ.1) := placed a b h (a.tape.pivot _ h)
  have s (o) (h : o < η.1) : ∃ k, Mount n κ η k o := by
    obtain ⟨k,r⟩ := placed b a h (b.tape.pivot _ h)
    exact ⟨k,Prefixes.back r⟩
  choose! f p using u
  choose! g q using s
  refine ⟨f,g,p,q,?_,?_⟩
  · intro k h
    have r := p _ h
    have t := q _ r.new
    have c := a.tape.pivot _ h
    have y : Old.pin n κ k ∈ Old.area n κ (g (f k)) := by rw [t.zone,← r.zone];exact c
    exact le_antisymm (le_of_not_gt (fun e => lt_irrefl _ ((earlier r t c y).mp e)))
      (le_of_not_gt (fun e => lt_irrefl _ ((earlier t r y c).mp e)))
  intro l h
  have r := q _ h
  have t := p _ r.old
  have c := a.tape.pivot _ r.old
  exact le_antisymm (le_of_not_gt (fun e => lt_irrefl _ ((earlier r t c c).mpr e)))
    (le_of_not_gt (fun e => lt_irrefl _ ((earlier t r c c).mpr e)))


theorem anchored (h : ∀ k < κ.1, Law n (replica n π κ) k) : Consistent (A₁) := by
  have price₀ (k) (a : Slip F (Fin n)) (x : Has (A₁) k a) :
      Selected (replica n π κ) n k a.center ∧
      (replica n π κ).price n k a.center = a.bottom ∧
      (replica n π κ).price n (k+1) a.center = a.bottom + a.width := by
    have r := h k x.valid
    have y : ((replica n π κ).flags k).1 = a.center.val := x.pin
    have p : Laurel.pivot n (replica n π κ) k = a.center := Fin.ext (r.pin.symm.trans y)
    have s : Selected (replica n π κ) n k a.center := p ▸ r.inside
    have b : (replica n π κ).price n k a.center = a.bottom := by
      rw [← p,r.base];exact x.base
    have t : ((replica n π κ).flags k).2.2.2.1 = a.width := x.time
    refine ⟨s,b,?_⟩
    rw [Vote.price_succ,ite_eq_left s,ite_eq_left y,b,t]
  refine ⟨fun k a x => (x.area _).mp (price₀ _ _ x).1,?_⟩
  intro k a b h i g
  rw [← (price₀ _ _ i).2.1,g,(price₀ _ _ h).2.2]

theorem raw_ticket {δ' : Bool} {γ' : Upper (Fin n)} {P' : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {s : Fin n → ℤ}
    (u : Rows n κ η)
    (old : Upper.Kept (A₁).Known δ 0 γ f π p (signs χ) P A₀)
    (v : Upper.Kept (A₂).Known δ' 0 γ' ψ π q s P' E)
    (a : κ.1 = γ.nodes) (b : η.1 = γ'.nodes) (r : Ripe γ)
    (h : Tidy.Invoice n κ ν W) : Tidy.Invoice n η ν W ∧ Consistent (A₂) := by
  have x (k) (z : k < η.1) : Law n (replica n π η) k :=
    NR15.Root.Labels.laws (x:=replica n π η) v.taped (by intro i w;omega)
      (fun i _ => by symm; exact dite_eq_left i.isLt) (Nat.zero_le _) (by rwa [zero_add,← b])
  have t (k) (h : k < κ.1) : lengthAt (A₁) k = lengthAt (A₂) (u.f k) := by
    have j := (Needles.straight old r a).2 k h
    have p := (u.enter k h).time
    change (κ.2.1.2 k).2.2.2.1 = (η.2.1.2 (u.f k)).2.2.2.1
    omega
  exact ⟨u.ticket t (u.synchronized t (fun _ => verdict old a) x) h,anchored x⟩

theorem fold_ticket (v : Trace n κ η) (w : Wide n κ) (c : Consistent (A₁))
    (h : Tidy.Invoice n κ ν W) : Tidy.Invoice n η ν W := by
  obtain ⟨xs,u,s⟩ := folded v w
  obtain ⟨Z,y,p⟩ := h.amount
  exact ⟨Z,y,Agrees.fold (S:={i | i ∈ Z}) p c u.2 u.1 s.2 s.1⟩

theorem fold_depth (v : Trace n κ η) (w : Wide n κ)
    (u : Depth n κ (Weave.marked N H b χ κ) T) :
    Depth n η (Weave.marked N H b χ η) T := by
  obtain ⟨xs,h,s⟩ := folded v w
  intro i
  refine le_trans ?_ (u i)
  have y (φ : Replace.Packet F) :
      (range φ.1).filter (fun k => Weave.marked N H b χ φ k ∧ i ∈ Old.area n φ k) =
      NR15.Flag.Lax.picked φ (fun L j => (↑(N*b):ℤ) < Weave.sizeAt N H χ L j ∧ i ∈ L) := by
    unfold NR15.Flag.Lax.picked
    exact align_decision _ _ _ _
  rw [y,y]
  exact score_le h s _

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil

