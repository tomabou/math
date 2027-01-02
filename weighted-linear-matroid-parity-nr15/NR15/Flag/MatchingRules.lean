import NR15.Root.MdSweep
import NR15.Flag.MatchingRetie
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

theorem by_zone (v : Old.area n κ k = Old.area n η o)
    (u : unmarked n κ ν lit N H a k) : unmarked n η ν lit N H a o := by
  have r := quiet_iff.mp u.2
  refine ⟨?_,quiet_iff.mpr (by rwa [← v])⟩
  rw [Slice.heavy,← v]
  exact u.1

theorem Rows.echo (u : Rows n κ η) (d : Charted n κ χ z)
    (b : Match.Straight n χ₁ η)
    (s : Mount n κ η o k) : Pine.Echo n κ η (Old.area n κ o) o k := by
  intro i y
  apply Eq.symm
  apply code_prefix (Nat.succ.inj (s.rank _ y))
  intro l h c
  have q := u.exit _ (h.trans s.new)
  exact ⟨_,paired d b q,q.rank _ (by rwa [q.zone])⟩

theorem Rows.reorder (u : Rows n κ η) (d : Match.Straight n χ κ)
    (b : Match.Straight n χ₁ η) :
    chain (Reel.step n κ) (unmarked n κ ν lit N H a) κ.1 =
    chain (Reel.step n η) (unmarked n η ν lit N H a) η.1 := by
  apply Filtered.reorder (R:=Mount n κ η)
  · intro k h c
    exact ⟨_,u.forward h,by_zone (u.enter _ h).zone c,u.enter _ h⟩
  · intro l h c
    exact ⟨_,u.back h,by_zone (u.exit _ h).zone.symm c,u.exit _ h⟩
  · exact fun _ _ x => x.step
  · exact fun _ _ _ x y => unique b x y
  · exact fun _ _ _ x y => unique d (Prefixes.back x) (Prefixes.back y)
  intro k l r o x y h s
  apply (b.ordered.localAt l x.new).comm (b.ordered.localAt o y.new)
  apply Set.disjoint_left.mpr
  intro i p t
  have g := Charted.strict s p
  rw [← x.zone] at p
  rw [← y.zone] at t
  rw [← x.rank _ p,← y.rank _ t] at g
  exact (Charted.strict h t).not_ge g.le

def chosen (n N H a : ℕ) (κ : Replace.Packet F) (lit : Mem Bool) (ν : Fin n → Prop) : Set ℕ :=
  {k | k < κ.1 ∧ unmarked n κ ν lit N H a k}

structure Rules (n N H a : ℕ) [NeZero n] (κ : Replace.Packet F) (lit : Mem Bool)
    (π : Fin n → ℤ) (ν : Fin n → Prop) : Prop where
  earlier : ∀ k ∈ chosen n N H a κ lit ν, Pine.Earlier n κ (Old.area n κ k) κ.1
  wins : ∀ k ∈ chosen n N H a κ lit ν, Cedar.Wins (replica n π κ) n k

theorem Rules.ready (v : Rules n N H a κ lit π ν)
    (c : Charted n κ χ z) (b : Match.Straight n χ₁ η) (u : Rows n κ η)
    (d : Upper.Kept (A₁).Known true 0 γ f π p (signs χ) P A₀)
    (w : κ.1 = γ.nodes) (r : Ripe γ)
    (p₀ : Cedar.Legal n η) (s : Canopy.Sorted n η)
    (e : ∀ i : Fin n, x.2 i.val = π i) :
    Cedar.Initial (proxy x η) n (chosen n N H a η lit ν) := by
  refine ⟨fun _ p => p.1,?_,?_⟩
  · rintro k ⟨h,m⟩ l y i k₁ l₁
    have sub := (b.ordered.monotone _ _ y h).resolve_right
      (fun j => Set.disjoint_left.mp j k₁ l₁)
    exact ⟨y.trans h,down l (y.trans h) k h sub m.1,quiet_iff.mpr ((quiet_iff.mp m.2).sub sub)⟩
  rintro k ⟨h,m⟩
  have y := u.exit k h
  have t : u.g k ∈ chosen n N H a κ lit ν := ⟨y.old,by_zone y.zone.symm m⟩
  have p₁ := Pine.fromSorted (Z:=Old.area n κ (u.g k)) (p₀.valid s)
  have names (k) (l : k < κ.1) : ∃ i ∈ Old.area n κ k, (κ.2.1.2 k).1 = i.val :=
    ⟨_,c.tape.pivot _ l,c.tape.addr _ l⟩
  have form : Pine.Shape n κ := by
    refine ⟨?_,names⟩
    intro j k h l i p q
    exact (d.taped.span.nested j k (Nat.zero_le _) h (by rwa [zero_add,← w])).resolve_right
      (fun v => v i p q)
  have valid : Cedar.Legal n κ := ⟨(Needles.straight d r w).2,names⟩
  have narrow : Cedar.Narrow (replica n π κ) n (u.g k) :=
    NR15.Root.Labels.narrow (x:=replica n π κ) d.taped (by intro i h;omega)
      (fun i _ => by symm;exact dite_eq_left i.isLt) rfl (Nat.zero_le _) (by
        rw [Nat.zero_add,← w];exact y.old)
  refine Pine.pair_rules (X:=replica n π κ) (Y:=proxy x η) (k:=u.g k) (l:=k)
    ⟨valid,v.earlier _ t⟩ ⟨p₀,p₁.2⟩ form p₁.1 y.old h (paired c b y) (u.echo c b y)
    ?_ ⟨v.wins _ t,narrow⟩
  intro j _
  change _ = x.2 j.val
  rw [e]
  exact dite_eq_left j.isLt

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
