import NR15.Tier.UyMount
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

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

set_option maxHeartbeats 850000 in
theorem preserved_upper
    (a : Upper.Kept (orderTag n κ).Known false 0 γ root π p (signs χ) P A₀)
    (d : κ.1 = γ.nodes)
    (b : Upper.Kept (orderTag n (Retie.next n κ x.2)).Known true 0 γ root π q (signs χ) P' B₀)
    (v : Restitch.Played (orderTag n (Retie.next n κ x.2)) γ.zone π)
    (c : ∀ i ∈ γ.zone, x.2 i.val = π i) (s : Cedar.Initial (proxy x κ) n I) :
    Laurel.Preserved n (proxy x κ) (proxy x (Retie.next n κ x.2)) I := by
  let D := Retie.job n κ x.2
  let e : Fin n ≃ Fin D.width := Equiv.refl _
  have r : Postorder.Readable D e (leafValues n x) ∅ (Middle.silent F n) :=
    ⟨fun _ => rfl,fun _ => iff_of_false Bool.false_ne_true id,fun _ h => h.elim⟩
  have l : (D.archive e).Span 0 D.count γ.zone := by
    have z := a.taped.span
    rw [Nat.zero_add,← d] at z
    exact z
  have f := r.feed (Postorder.sound l)
  have g := Weave.rated b d v (proxy x (Retie.next n κ x.2)) rfl c
  have p₀ (k) (h : k < κ.1) : Laurel.Law n (proxy x κ) k :=
    NR15.Root.Labels.laws (x:=proxy x κ) a.taped (by intro i w;omega)
      (fun _ m => (c _ m).symm) (Nat.zero_le _) (by rwa [zero_add,← d])
  have p₁ (k) (h : k < κ.1) : Laurel.Law n (proxy x (Retie.next n κ x.2)) k :=
    NR15.Root.Labels.laws (x:=proxy x (Retie.next n κ x.2)) b.taped (by intro i w;omega)
      (fun _ m => (c _ m).symm) (Nat.zero_le _) (by rwa [zero_add,← d])
  have w : Laurel.Run (proxy x κ) (proxy x (Retie.next n κ x.2)) (D.session e) :=
    Laurel.build (D:=D) (e:=e) rfl (fun _ => rfl) rfl p₀ p₁ l g f
  apply Laurel.retain w f s (fun _ _ _ _ a => a.elim)
  intro k _ i _
  exact ⟨(r.initial Set.univ i trivial).trans (ite_eq_right id),rfl⟩

theorem alike_upper
    (a : Upper.Kept (orderTag n κ).Known false 0 γ root π p (signs χ) P A₀)
    (d : κ.1 = γ.nodes)
    (b : Upper.Kept (orderTag n (Retie.next n κ x.2)).Known true 0 γ root π q (signs χ) P' B₀)
    (v : Restitch.Played (orderTag n (Retie.next n κ x.2)) γ.zone π)
    (c : ∀ i ∈ γ.zone, x.2 i.val = π i) (s : Pine.Proper n x κ ν) :
    Reel.Alike κ (Retie.next n κ x.2) ν := by
  have h := preserved_upper a d b v c s
  refine ⟨h.count,?_,?_⟩
  · intro k d i
    have t := Set.ext_iff.mp (h.group k d) i
    exact Bool.eq_iff_iff.mpr t.symm
  intro k d l
  exact Pine.equal d d (h.same k ⟨d,fun ⟨i,g,y⟩ => l ⟨i,y,g⟩⟩)

end NR53.Repair.Actual.Middle.Veil
