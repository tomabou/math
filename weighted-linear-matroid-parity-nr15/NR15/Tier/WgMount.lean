import NR15.Tier.WfMount
import NR15.Flag.GlassBasis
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

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle


theorem from_stage (w : StageAt τ f z V K M)
    (l : (Repair.printed z).1 = (n,d)) (s : State n k z) :
    Observed.Source n d z := by
  have r := roots_for w
  obtain ⟨P,u⟩ := r.shelfFamily
  have q := Middle.shown (congrArg Prod.fst l) w.typed
  refine ⟨l,Branched.live_shelves (L:=Set.univ) (T:=P) r.view r.valid
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q (fun _ y => u _ y.2) s.sums,Set.univ,?_⟩
  refine tier_trace (T:=P) (a:=currentPin n z) (L:=Set.univ) r.valid (fun _ => Iff.rfl)
    (fun _ a => (a trivial).elim) r.fixed q (fun _ h => u _ h.2) ?_
  intro j y
  have h := s.layered j
  rw [y.2] at h
  have b : Hubs.side (Front.small n z.1.1.1.1.1.2) = Branched.rowBits n d := by
    have t : z.1.1.1.1.1.2 = d := congrArg Prod.snd l
    ext i
    simp [Hubs.side,Front.small,Branched.rowBits,t]
  rw [b] at h
  exact h

open Spin.Fold
theorem Image.silent (u : Image m root X d z J K γ P A₀)
    (s : Observed.Source n d z) (b : Wide n (logbook z)) (c : Cedar.Distinct n (logbook z)) :
    Reduce.Peel.Trace n (logbook z) (logbook z) := by
  let q := fun i : Fin n => Glass.depth (logbook z) i.val (logbook z).1
  have a : Prefixes.Safe n (logbook z) q := by
    refine ⟨fun k e _ => b k e,?_⟩
    intro k e _ y p
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (c k (by omega) _ e y p)
  have p : ∀ k < (logbook z).1, Protected n (logbook z) q k := by
    intro k v
    have f := u.taped.tape.pivot k v
    exact ⟨_,f,Glass.depth_lt f v⟩
  obtain ⟨L,xs,t,_⟩ := s.organized
  refine ⟨xs,t,?_⟩
  have h : ∀ ys : List (Slip F (Fin n)), Read (orderTag n (logbook z)) 0 ys →
      Prefixes.trimmed ys = ys := by
    intro ys
    induction ys with
    | nil => rintro _;rfl
    | cons l ys ih =>
      intro g
      have f := g
      rw [Read,Nat.zero_add,has_note] at f
      obtain ⟨w,e⟩ := a.stays g (p _ f.1.1)
      have d' := ih f.2
      simp [Prefixes.trimmed,broad,e,tiny,w] at d' ⊢
      exact d'
  rw [show broad (Spin.Fold.fold xs) = xs from h xs t.2]
  exact t

theorem Image.frame (u : Image m root X d z J K γ P A₀)
    (g : Graded J (rowBits n d) Bool.not) :
    ∃ Y : Grid F, Flip.Encodes (rawBoard n d Y)
      (physical (forestForm (⟨0,fun _ => rfl⟩ : Form F (Fin n → F)) A₀)) (rowBits n d) := by
  let E : Form F (Fin n → F) := ⟨0,fun _ => rfl⟩
  let A := physical (forestForm E A₀)
  let R : Grid F := fun i j => if p : i < n then if q : j < n then A ⟨i,p⟩ ⟨j,q⟩ else 0 else 0
  refine ⟨R,rfl,fun i => congrFun (Retie.lit_bits n d) i,fun i j _ => ?_,(forestForm E A₀).table_alt _,?_⟩
  · change R i.val j.val = A i j
    simp [R]
  have c := u.detail.kept.taped.built.confined
  rw [u.detail.zone] at c
  have a := whole u.roots.view (fun i => (u.gate.closed i).symm) u.gate.flat c
    (u.restore.symm ▸ u.detail.samples)
  intro i j h
  apply g i j
  intro y
  apply h
  rw [a.project c.one E (Set.mem_univ i) (Set.mem_univ j),u.restore,Reader.blocked,Matrix.of_apply,y]
  simp [E]

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
