import NR53.UncutConsole
import NR53.UncutFund

/-! Bringing the current observation and pile tops to the command generators. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

section

structure Legal (J : Issuer F) (A : I → Track F) (p : Relay.Scan F) (g : Device F)
    (δ : ℝ) (j : I → ℕ) (T : I → ℝ) : Prop where
  witness : ∀ i, Recorded J (A i)
  running : ∀ i, j i < (A i).stops
  prices : ∀ i, Fund J (A i) p g δ (j i) (T i)
  exponent : 0 < δ
  scan : ∃ c, Relay.Performs p c
  direct : Direct g

namespace Legal
variable (h : Legal J A₃ p₁ g₃ δ j₃ T)
include h

theorem funds : Budget T := fun i => (h.prices i).one

theorem state_len (i : I) (j : ℕ) : (((A₃ i).states j).1.1.1.1.1.1:ℝ) ≤ T i := by
  rw [(h.witness i).toSound.length_at j]
  exact (h.prices i).len

theorem desk_input :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => dock ((A₃ i).states (j₃ i)).1.1 ((A₃ i).frame (j₃ i))) T := by
  have q := (console_base A₃ p₁ g₃ j₃ T).snd.snd
  exact (q.fst.pair q.snd.snd.fst.snd).seq (read_dock h.funds (fun i => h.state_len i (j₃ i)))

theorem head_input :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => heads (A₃ i).wide ((A₃ i).states (j₃ i))) T := by
  have q := console_base A₃ p₁ g₃ j₃ T
  exact (q.fst.fst.fst.pair q.snd.snd.fst).seq
    (read_heads h.funds (fun i => (h.prices i).len))

theorem part :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => control ((A₃ i).states (j₃ i)) ((A₃ i).frame (j₃ i))
        ((A₃ i).stored p₁ g₃ (j₃ i))) T := by
  have q := console_base A₃ p₁ g₃ j₃ T
  exact h.desk_input.pair q.snd.snd.snd.snd.snd.snd

theorem cards :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => unplug (contact ((A₃ i).states (j₃ i)))) T := by
  obtain ⟨_,e⟩ := h.scan
  exact (h.part.thenFixed fixed_reduced h.funds).fst.congr fun i =>
    congrArg Prod.fst (reduced_eq (reconstructed (h.witness i) e (h.running i).le) _)

end Legal

end

/-! The next clock state is computed from the actual commands sent to the physical matrix. -/
namespace Legal
variable {L : Legal J A₃ p₁ g₃ δ j₃ T}
variable (h : Legal J A₃ p₁ g₃ δ j₃ T)

section

include h

theorem block :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => Relay.blockOf (stageAt (A₃ i).start (j₃ i))) T := by
  have q := (console_base A₃ p₁ g₃ j₃ T).snd.snd.fst
  have y := q.seq (arm_paid h.funds (fun i => h.state_len i (j₃ i)))
  refine (y.pair h.cards).seq (Relay.preset_cost Fixed.left Fixed.right h.funds ?_)
  intro i
  let a := A₃ i
  change (((a.states (j₃ i)).1.1.1.1.1.2+1:ℕ):ℝ) ≤ T i ∧
    (((a.states (j₃ i)).1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i
  rw [(h.witness i).toSound.top_at,(h.witness i).toSound.length_at]
  exact ⟨(Nat.cast_le.mpr (Nat.succ_le_succ (h.witness i).fit.sub)).trans (h.prices i).enough,
    (h.prices i).enough⟩

theorem request :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => (J.request.run ((A₃ i).frontArg p₁ g₃ (j₃ i))).1) T := by
  have q := (console_base A₃ p₁ g₃ j₃ T).snd.fst.pair h.part
  exact q.seq (available J.request (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (h.prices i).sending))

theorem middle_desk :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => (A₃ i).desk ((A₃ i).middle (j₃ i))) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := console_base A₃ p₁ g₃ j₃ T
  have f := q.fst.snd.fst.pair (h.request.pair q.snd.snd.snd.snd.fst)
  exact f.seq ((run_before h.exponent e h.witness h.running g₃).mono (fun i => (h.prices i).before))

theorem next_row :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => (A₃ i).row p₁ (j₃ i+1)) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := console_base A₃ p₁ g₃ j₃ T
  have f := q.fst.snd.snd.snd.pair ((q.snd.snd.snd.fst.pair h.block).pair
    (h.middle_desk.snd.pair q.snd.snd.snd.snd.snd.fst))
  exact f.seq ((alarm_loop e (fun i => (h.witness i).toSound) h.running).mono
    (fun i => (h.prices i).clock))

theorem delay :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => elapsed ((A₃ i).states (j₃ i))) T := by
  obtain ⟨_,e⟩ := h.scan
  exact h.next_row.snd.fst.congr fun i => ((h.witness i).toSound.result e (h.running i)).1

end

/-! The second segment uses the new owners, the actual countdown and the first snapshot. -/
section

include h

theorem metadata :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => thin ((A₃ i).states (j₃ i+1))) T := by
  have q := (console_base A₃ p₁ g₃ j₃ T).snd.snd.fst
  have f := q.pair (h.cards.pair h.delay)
  have b := f.seq (forward_paid h.funds (fun i => h.state_len i (j₃ i)))
  have r := b.seq (backward_paid h.funds (fun i => h.state_len i (j₃ i)))
  exact r.congr fun i => (round_exact _).trans (congrArg thin (state_next _ _).symm)

theorem new_owners :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => owners (hopBack ((A₃ i).states (j₃ i)))) T := by
  refine (h.metadata.seq (read_names h.funds ?_)).congr (fun i => congrArg owners (state_next _ _))
  intro i
  rw [(h.witness i).toSound.length_at]
  exact (h.prices i).enough

theorem resume :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => (J.resume.run ((A₃ i).backArg p₁ g₃ (j₃ i))).1) T := by
  have q := (console_base A₃ p₁ g₃ j₃ T).snd.fst
  have a := (q.pair (h.part.pair (h.head_input.pair h.delay))).pair h.new_owners
  exact a.seq (available J.resume (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (h.prices i).sending))

theorem next_desk :
    Paid F (ready A₃ p₁ g₃ j₃)
      (fun i => (A₃ i).desk ((A₃ i).pos (j₃ i+1))) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := (console_base A₃ p₁ g₃ j₃ T).fst.snd.fst
  have f := q.pair (h.resume.pair h.middle_desk)
  exact f.seq ((run_after h.exponent e h.witness h.running g₃).mono (fun i => (h.prices i).after))

end

end Legal

end Track
end Timeline
end Uncut

end NR53.Phys
