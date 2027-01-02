import NR15.Port.Guide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}

theorem own_in (a : i ∈ realm e) : Own e i = Recording.label e i := ite_eq_left a

theorem own_out (a : i ∉ realm e) : Own e i = i := ite_eq_right a

theorem own_fixed (e : Reprice.Task (Ordinary.Name p S) n) (i : Fin n) :
    Own e (Own e i) = Own e i := by
  by_cases h : i ∈ realm e
  · rw [own_in h,own_in (root_in h)]
    simp [Recording.label]
  rw [own_out h,own_out h]

theorem own_pair (e : Reprice.Task (Ordinary.Name p S) n) (j : Fin p) :
    localName (Own e) (e.snd (.inl j)) (e.fst (.inl j)) := by
  have h : e.snd (.inl j) ∈ realm e := ⟨(j,true),rfl⟩
  have b : e.fst (.inl j) ∈ realm e := ⟨(j,false),rfl⟩
  refine ⟨by simp [own_in h,Recording.label],by simp [own_in b,Recording.label],?_⟩
  intro k v
  have a : k ∈ realm e := by
    by_contra f
    rw [own_out f] at v
    exact f (v.symm ▸ h)
  rw [own_in a] at v
  have g : e.name k = .inl j := by simpa [Recording.label] using congrArg e.name v
  exact (e.pairs k g).symm

theorem fixed_real (u : α.Pairs (realPair e)) :
    α.Pairs (localName (Own e)) ∧ α.Pairs (mates (layout e)) := by
  induction α with
  | void => exact ⟨trivial,trivial⟩
  | pair i j =>
    obtain ⟨k,rfl,rfl⟩ := show realPair e i j from u
    exact ⟨own_pair _ _,k,true,rfl,rfl⟩
  | merge _ _ a b => exact ⟨⟨(a u.1).1,(b u.2).1⟩,(a u.1).2,(b u.2).2⟩
  | stretchBy _ _ a => exact a u

theorem uniforms (u : α.Pairs (realPair e)) (a : Twin (layout e) χ) :
    α.uniform χ := by
  induction α with
  | void => trivial
  | pair i j =>
    obtain ⟨k,rfl,rfl⟩ := show realPair e i j from u
    exact (a k).symm
  | merge _ _ b c => exact ⟨b u.1,c u.2⟩
  | stretchBy _ _ b => exact b u

theorem partners (e : Reprice.Task (Ordinary.Name p S) n) : Partners (realm e) := by
  intro j a
  obtain ⟨k,rfl|rfl⟩ := external a
  · exact ⟨_,gate_out e k,(gate_pair e k).symm⟩
  · exact ⟨_,unit_out e k,gate_pair e k⟩

theorem no_raw_site (α : Spin.Structure (Fin n)) (l : ℤ) (β : Spin.Structure (Fin n)) :
    ¬ (raw α).Site l β := by
  induction α with
  | void | pair => exact id
  | merge _ _ f g => exact fun a => Or.elim a f g
  | stretchBy _ _ a => exact a


end NR15.Port
