import NR15.Flag.LeafTimed
import NR53.UncutThrough

set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut
open Front Front.Look
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {x : I → Cabinet F}

theorem read_full_heads {m : I → ℕ} (h : Budget T) (l : ∀ i, (m i:ℝ) ≤ T i) :
    Paid F (fun i => (m i,thin (x i))) (fun i => fullHeads (m i) (x i)) T := by
  have u := Fixed.var (F:=F) (X:=ℕ × Cabinet F)
  have w := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  have g := w.fst.snd.snd.get w.snd
  have p := (w.fst.snd.snd.get (w.snd.dec w.fst.fst)).snd.fst
  have z := Fixed.by_test (w.snd.lt w.fst.fst) (g.fst.pair (top_cost g).snd.snd.fst)
    (p.pair (.lit 0))
  let U := fun i => T i + T i
  have b : Budget U := fun i => by unfold U; linarith [h i]
  have e (i) : ((m i + m i : ℕ):ℝ) ≤ U i := by
    rw [Nat.cast_add]
    exact add_le_add (l i) (l i)
  exact ((u.fst.inc u.fst).payTab ((Fixed.num 0).pair (.lit 0)) z
    (fun i => (m i,thin (x i))) b e).grow 2 (fun _ => by unfold U; norm_num; linarith)

end NR53.Phys.Uncut
end



set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def console_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) : Console F :=
  (a.options,i,thin (a.states i),heldAt a.start i,a.desk (a.pos i),a.row p i,a.stored_layer p g i)

def ready_layer (A : I → Track F) (p : Relay.Scan F) (g : LayerDevice F) (j : I → ℕ) :=
  fun i => (A i).console_layer p g (j i)

theorem console_base_layer (A : I → Track F) (p : Relay.Scan F) (g : LayerDevice F) (j : I → ℕ)
    (T : I → ℝ) :
    Paid F (ready_layer A p g j) (ready_layer A p g j) T := Paid.input

section

structure LayerOpening (a : Track F) (t : ℝ) : Prop where
  sound : a.LayerSound
  time : (a.opening:ℝ) ≤ t

namespace LayerOpening
variable {t₄ : ℝ} (x₄ : LayerOpening a₃ t₄)
include x₄

theorem sizes : (a₃.high:ℝ) ≤ t₄ ∧ (a₃.cols:ℝ) ≤ t₄ ∧
    (setupTime (initial a₃.start).1.1 (initial a₃.start).1.2.1:ℝ) ≤ t₄ := by
  have e := x₄.time
  unfold opening at e
  push_cast at e
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem length : ((a₃.wide+1:ℕ):ℝ) ≤ t₄ :=
  (Nat.cast_le.mpr x₄.sound.fit.cols).trans x₄.sizes.2.1

theorem one : 1 ≤ t₄ := (show (1:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) by simp).trans x₄.length

theorem width : (a₃.wide:ℝ) ≤ t₄ := (Nat.cast_le.mpr (Nat.le_succ _)).trans x₄.length

theorem depth : ((a₃.top+1:ℕ):ℝ) ≤ t₄ :=
  (Nat.cast_le.mpr (Nat.succ_le_succ x₄.sound.fit.sub)).trans x₄.length

end LayerOpening

end

end Track
end Timeline
end Uncut

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def charge_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (δ : ℝ) (i : ℕ) : ℝ :=
  ((a.wide+1:ℕ):ℝ) + a.frontCost δ i + a.backCost δ i + a.alarmCost p i +
    a.issuance_layer J p g i + a.advanceCost_layer p g i

structure LayerFund (J : Issuer F) (a : Track F) (p : Relay.Scan F) (g : LayerDevice F)
    (δ : ℝ) (i : ℕ) (T : ℝ) : Prop where
  enough : ((a.wide+1:ℕ):ℝ) ≤ T
  before : a.frontCost δ i ≤ T
  after : a.backCost δ i ≤ T
  clock : a.alarmCost p i ≤ T
  sending : (a.issuance_layer J p g i:ℝ) ≤ T
  reading : (a.advanceCost_layer p g i:ℝ) ≤ T

theorem funded_layer (u : i₀ < a₃.stops) :
    LayerFund J a₃ p₁ g₃ δ i₀ (a₃.charge_layer J p₁ g₃ δ i₀) := by
  have b := front_one (δ:=δ) u
  have c := back_one (δ:=δ) u
  have e := alarm_one (p₁:=p₁) u
  have f : (0:ℝ) ≤ a₃.issuance_layer J p₁ g₃ i₀ := by positivity
  have r : (0:ℝ) ≤ a₃.advanceCost_layer p₁ g₃ i₀ := by positivity
  have z : (0:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) := by positivity
  unfold charge_layer
  constructor <;> linarith only [b,c,e,f,r,z]

theorem LayerFund.len {t : ℝ} (h : LayerFund J a₃ p₁ g₃ δ i₀ t) : (a₃.wide:ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.le_succ _)).trans h.enough

theorem LayerFund.one {t : ℝ} (h : LayerFund J a₃ p₁ g₃ δ i₀ t) : 1 ≤ t :=
  (show (1:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) by simp).trans h.enough

theorem LayerSound.length_at (x : a₃.LayerSound) (i : ℕ) : (a₃.states i).1.1.1.1.1.1 = a₃.wide :=
  (congrArg Prod.fst (dims _ i)).trans x.axes

theorem LayerSound.top_at (_x : a₃.LayerSound) (i : ℕ) : (a₃.states i).1.1.1.1.1.2 = a₃.top :=
  congrArg Prod.snd (dims _ i)

end Track

end Timeline

end Uncut

end NR53.Phys

end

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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

section

structure LayerLegal (J : Issuer F) (A : I → Track F) (p : Relay.Scan F) (g : LayerDevice F)
    (δ : ℝ) (j : I → ℕ) (T : I → ℝ) : Prop where
  witness : ∀ i, LayerRecorded J (A i)
  running : ∀ i, j i < (A i).stops
  prices : ∀ i, LayerFund J (A i) p g δ (j i) (T i)
  exponent : 0 < δ
  scan : ∃ c, Relay.Performs p c
  direct : LayerDirect g

namespace LayerLegal
variable (h : LayerLegal J A₃ p₁ g₃ δ j₃ T)
include h

theorem funds : Budget T := fun i => (h.prices i).one

theorem state_len (i : I) (j : ℕ) : (((A₃ i).states j).1.1.1.1.1.1:ℝ) ≤ T i := by
  rw [(h.witness i).toLayerSound.length_at j]
  exact (h.prices i).len

theorem desk_input :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => dock ((A₃ i).states (j₃ i)).1.1 ((A₃ i).frame (j₃ i))) T := by
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).snd.snd
  exact (q.fst.pair q.snd.snd.fst.snd).seq (read_dock h.funds (fun i => h.state_len i (j₃ i)))

theorem head_input :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => heads (A₃ i).wide ((A₃ i).states (j₃ i))) T := by
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  exact (q.fst.fst.fst.pair q.snd.snd.fst).seq
    (read_heads h.funds (fun i => (h.prices i).len))

theorem full_head_input :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => fullHeads (A₃ i).wide ((A₃ i).states (j₃ i))) T := by
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  exact (q.fst.fst.fst.pair q.snd.snd.fst).seq
    (read_full_heads h.funds (fun i => (h.prices i).len))

theorem part :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => control ((A₃ i).states (j₃ i)) ((A₃ i).frame (j₃ i))
        ((A₃ i).stored_layer p₁ g₃ (j₃ i))) T := by
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  exact h.desk_input.pair q.snd.snd.snd.snd.snd.snd

theorem cards :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => unplug (contact ((A₃ i).states (j₃ i)))) T := by
  obtain ⟨_,e⟩ := h.scan
  exact (h.part.thenFixed fixed_reduced h.funds).fst.congr fun i =>
    congrArg Prod.fst (reduced_eq (reconstructed_layer (h.witness i) e (h.running i).le) _)

end LayerLegal

end

namespace LayerLegal
variable {L : LayerLegal J A₃ p₁ g₃ δ j₃ T}
variable (h : LayerLegal J A₃ p₁ g₃ δ j₃ T)

section

include h

theorem block :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => Relay.blockOf (stageAt (A₃ i).start (j₃ i))) T := by
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).snd.snd.fst
  have y := q.seq (arm_paid h.funds (fun i => h.state_len i (j₃ i)))
  refine (y.pair h.cards).seq (Relay.preset_cost Fixed.left Fixed.right h.funds ?_)
  intro i
  let a := A₃ i
  change (((a.states (j₃ i)).1.1.1.1.1.2+1:ℕ):ℝ) ≤ T i ∧
    (((a.states (j₃ i)).1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i
  rw [(h.witness i).toLayerSound.top_at,(h.witness i).toLayerSound.length_at]
  exact ⟨(Nat.cast_le.mpr (Nat.succ_le_succ (h.witness i).fit.sub)).trans (h.prices i).enough,
    (h.prices i).enough⟩

theorem request :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => (J.request.run ((A₃ i).frontArg_layer p₁ g₃ (j₃ i))).1) T := by
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).snd.fst.pair h.part
  exact q.seq (available J.request (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (h.prices i).sending))

theorem middle_desk :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => (A₃ i).desk ((A₃ i).middle (j₃ i))) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  have f := q.fst.snd.fst.pair (h.request.pair q.snd.snd.snd.snd.fst)
  exact f.seq ((run_before_layer h.exponent e h.witness h.running g₃).mono (fun i => (h.prices i).before))

theorem next_row :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => (A₃ i).row p₁ (j₃ i+1)) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  have f := q.fst.snd.snd.snd.pair ((q.snd.snd.snd.fst.pair h.block).pair
    (h.middle_desk.snd.pair q.snd.snd.snd.snd.snd.fst))
  exact f.seq ((alarm_loop_layer e (fun i => (h.witness i).toLayerSound) h.running).mono
    (fun i => (h.prices i).clock))

theorem delay :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => elapsed ((A₃ i).states (j₃ i))) T := by
  obtain ⟨_,e⟩ := h.scan
  exact h.next_row.snd.fst.congr fun i => ((h.witness i).toLayerSound.result e (h.running i)).1

end

section

include h

theorem metadata :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => thin ((A₃ i).states (j₃ i+1))) T := by
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).snd.snd.fst
  have f := q.pair (h.cards.pair h.delay)
  have b := f.seq (forward_paid h.funds (fun i => h.state_len i (j₃ i)))
  have r := b.seq (backward_paid h.funds (fun i => h.state_len i (j₃ i)))
  exact r.congr fun i => (round_exact _).trans (congrArg thin (state_next _ _).symm)

theorem new_owners :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => owners (hopBack ((A₃ i).states (j₃ i)))) T := by
  refine (h.metadata.seq (read_names h.funds ?_)).congr (fun i => congrArg owners (state_next _ _))
  intro i
  rw [(h.witness i).toLayerSound.length_at]
  exact (h.prices i).enough

theorem resume :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => (J.resume.run ((A₃ i).backArg_layer p₁ g₃ (j₃ i))).1) T := by
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).snd.fst
  have a := (q.pair (h.part.pair (h.head_input.pair h.delay))).pair h.new_owners
  exact a.seq (available J.resume (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (h.prices i).sending))

theorem next_desk :
    Paid F (ready_layer A₃ p₁ g₃ j₃)
      (fun i => (A₃ i).desk ((A₃ i).pos (j₃ i+1))) T := by
  obtain ⟨_,e⟩ := h.scan
  have q := (console_base_layer A₃ p₁ g₃ j₃ T).fst.snd.fst
  have f := q.pair (h.resume.pair h.middle_desk)
  exact f.seq ((run_after_layer h.exponent e h.witness h.running g₃).mono (fun i => (h.prices i).after))

end

end LayerLegal

end Track
end Timeline
end Uncut

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical

section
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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}
namespace LayerLegal
variable {L : LayerLegal J A₃ p₁ g₃ δ j₃ T}
variable (h : LayerLegal J A₃ p₁ g₃ δ j₃ T)

include h

theorem next_input :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => (A₃ i).stepArg_layer p₁ g₃ (j₃ i)) T := by
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  have f := (h.metadata.pair h.next_desk.snd).seq
    (read_dock h.funds (fun i => h.state_len i (j₃ i+1)))
  have o := q.fst.snd.snd.fst
  have p := h.desk_input.pair (f.pair (h.full_head_input.pair h.next_row.snd.fst))
  have a := p.pair (o.fst.pair (o.snd.pair h.next_row.snd.snd.snd))
  exact ((a.pair q.snd.snd.snd.snd.snd.snd).pair q.fst.fst.snd).pair q.fst.fst.fst

theorem next_pocket :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (fun i => (A₃ i).stored_layer p₁ g₃ (j₃ i+1)) T := by
  have m (i : I) := next_direct_layer (a₃:=A₃ i) (p₁:=p₁) (i₀:=j₃ i) h.direct
  exact (h.next_input.seq (available g₃.step (fun i =>
    (Nat.cast_le.mpr (m i).2).trans (h.prices i).reading))).congr (fun i => (m i).1)

theorem step :
    Paid F (ready_layer A₃ p₁ g₃ j₃) (ready_layer A₃ p₁ g₃ (fun i => j₃ i+1)) T := by
  have q := console_base_layer A₃ p₁ g₃ j₃ T
  have t := q.snd.fst.thenFixed (Fixed.var.inc (.num 1)) h.funds
  have b := h.block.fst.congr fun i => update_cache (A₃ i) (j₃ i)
  exact q.fst.pair (t.pair (h.metadata.pair (b.pair
    (h.next_desk.pair (h.next_row.pair h.next_pocket)))))

end LayerLegal
end Track
end Timeline
end Uncut
end

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def balance_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (δ : ℝ) (i : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (a.stops-i), a.charge_layer J p g δ (i+k)

def debit_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (δ : ℝ) (i : ℕ) : ℝ :=
  if i < a.stops then a.charge_layer J p g δ i else 1

theorem debit_one_layer : 1 ≤ a₃.debit_layer J p₁ g₃ δ i₀ := by
  unfold debit_layer
  split
  · exact (funded_layer ‹_›).one
  · exact le_rfl

theorem balance_one_layer : 1 ≤ a₃.balance_layer J p₁ g₃ δ i₀ := by
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro j v
  have r := mem_range.mp v
  exact zero_le_one.trans (funded_layer (show i₀+j < a₃.stops by omega)).one

theorem balance_step_layer (s : i₀ < a₃.stops) :
    a₃.debit_layer J p₁ g₃ δ i₀ + a₃.balance_layer J p₁ g₃ δ (i₀+1) =
    a₃.balance_layer J p₁ g₃ δ i₀ := by
  rw [balance_layer,balance_layer,show a₃.stops - i₀ = a₃.stops-(i₀+1)+1 by omega,
    sum_range_succ',debit_layer,ite_eq_left s]
  simp only [Nat.add_zero,show ∀ k, i₀+1+k = i₀+(k+1) by intro k;omega]
  ring

theorem can_pay_layer : a₃.debit_layer J p₁ g₃ δ i₀ ≤ a₃.balance_layer J p₁ g₃ δ i₀ := by
  by_cases r : i₀ < a₃.stops
  · rw [← balance_step_layer r]
    exact le_add_of_nonneg_right (zero_le_one.trans balance_one_layer)
  · rw [debit_layer,ite_eq_right r];exact balance_one_layer

end Track

namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

theorem under_iff_layer {c : ℕ} (x : LayerRecorded J a₃) (q : ClosedAt a₃ c) (l : i₀ ≤ a₃.stops) :
    under (a₃.console_layer p₁ g₃ i₀,c) = true ↔ i₀ < a₃.stops := by
  change (if i₀ < c then decide (0 < leftTime (hopBack^[i₀] a₃.start)) else false) = true ↔ _
  by_cases p : i₀ < a₃.stops
  · rw [ite_eq_left (p.trans_le q.1),decide_eq_true (positive_steps x.script _ p)]
    exact iff_of_true rfl p
  obtain rfl : i₀ = a₃.stops := by omega
  split
  next h => simp [q.2 h]
  simp

theorem execute_capped_layer (v : ∀ i, LayerRecorded J (A₃ i)) (c : I → ℕ)
    (q : ∀ i, ClosedAt (A₃ i) (c i)) (d : 0 < δ)
    (e : Relay.Performs p₁ c₀) (h : LayerDirect g₃) :
    Paid F (fun i => ((A₃ i).console_layer p₁ g₃ 0,c i))
      (fun i => (A₃ i).console_layer p₁ g₃ (A₃ i).stops)
      (fun i => (A₃ i).balance_layer J p₁ g₃ δ 0) := by
  let S := Σ i, Fin ((A₃ i).stops+1)
  let a := fun s : S => A₃ s.1
  let j := fun s : S => s.2.val
  let r := fun s : S => (a s).stops - j s
  let X := fun s : S => ((a s).console_layer p₁ g₃ (j s),c s.1)
  let Y := fun s : S => ((a s).console_layer p₁ g₃ (a s).stops,c s.1)
  let T := fun s : S => (a s).balance_layer J p₁ g₃ δ (j s)
  let U := fun s : S => (a s).debit_layer J p₁ g₃ δ (j s)
  let Z := {s : S // under (X s) = true}
  have ok (s : S) : under (X s) = true ↔ j s < (a s).stops :=
    under_iff_layer (v s.1) (q s.1) (Nat.le_of_lt_succ s.2.isLt)
  have l (s : Z) := (ok s.val).mp s.property
  let next := fun s : Z => (⟨s.val.1,⟨j s.val+1,Nat.succ_lt_succ (l s)⟩⟩ : S)
  have legal : LayerLegal J (fun s : Z => a s.val) p₁ g₃ δ (fun s => j s.val) (fun s => U s.val) := by
    refine ⟨fun s => v s.val.1,l,?_,d,⟨_,e⟩,h⟩
    intro s
    dsimp only [U,debit_layer]
    rw [ite_eq_left (l s)]
    exact funded_layer (l s)
  have b : Budget U := fun _ => debit_one_layer
  have z (s : S) (w : under (X s) = false) : Y s = X s := by
    have m : ¬j s < (a s).stops := fun t => by rw [(ok s).mpr t] at w;contradiction
    have q : j s ≤ (a s).stops := Nat.le_of_lt_succ s.2.isLt
    exact Prod.ext (congrArg ((a s).console_layer p₁ g₃) (le_antisymm (le_of_not_gt m) q)) rfl
  have k (s : Z) : r (next s) < r s.val ∧ Y s.val = Y (next s) ∧
      U s.val + T (next s) ≤ T s.val := by
    refine ⟨?_,rfl,(balance_step_layer (l s)).le⟩
    change (a s.val).stops - (j s.val+1) < (a s.val).stops - j s.val
    have := l s
    omega
  have w := Paid.input (F:=F) (a:=fun s : Z => X s.val) (T:=fun s => U s.val)
  have t := Paid.guarded r next b (T:=T) (fun _ => can_pay_layer) z k (fixed_under.paid X b)
    ((w.fst.seq legal.step).pair w.snd)
  let init : I → S := fun i => ⟨i,⟨0,Nat.succ_pos _⟩⟩
  have p := t.pull fun i =>
    ⟨init i,c i,by simpa only [r,a,init,j,tsub_zero] using (q i).1⟩
  have f := Fixed.var (F:=F) (X:=Console F × ℕ)
  exact (((f.pair f.snd).paid _ (fun _ => balance_one_layer)).seq p).fst

end Track

end Timeline
end Uncut
end

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}
open Windows.Pending (fixed_start)
open Held (fixed_site)
namespace LayerOpening
variable (x₄ : ∀ i, LayerOpening (A₃ i) (T i))
include x₄

theorem funds : Budget T := fun i => (x₄ i).one

theorem initial_desk :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).desk ((A₃ i).pos 0)) T := by
  let X i := (A₃ i).launch
  have y := Fixed.var (F:=F) (X:=Launch F)
  have h := funds x₄
  have f := fixed_site (Fixed.var (F:=F) (X:=Launch F × ℕ)).snd
  have d := fixed_site (F:=F) (X:=Launch F) (Fixed.num 0)
  have l := y.fst.fst.fst.payTab d f X h (fun i => (x₄ i).sizes.1)
  have r := y.fst.fst.snd.payTab d f X h (fun i => (x₄ i).sizes.2.1)
  have b := ((fixed_start y.snd.snd.fst).paid X h).pair (l.pair r)
  simp only [pos,widthAt,zero_mul]
  exact (((Fixed.num 0).pair (.num 0)).paid X h).pair ((y.fst.fst.paid X h).pair b)

theorem prepare_bank :
    Paid F (fun i => (A₃ i).launch) (fun i => initial (A₃ i).start) T := by
  have y := Fixed.var (F:=F) (X:=Launch F)
  refine Relay.starter_cost y.snd.fst.fst.fst (funds x₄) ?_
  intro i
  change ((((A₃ i).top+1:ℕ):ℝ) ≤ T i ∧
    (((A₃ i).start.1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i)
  rw [(x₄ i).sound.axes]
  exact ⟨(x₄ i).depth,(x₄ i).length⟩

theorem initial_row (p : Relay.Scan F) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).row p 0) T := by
  have q := (prepare_bank x₄).seq ((boot_paid F _).mono (fun i => (x₄ i).sizes.2.2))
  have u := Fixed.var (F:=F) (X:=Plan × Banks)
  have z := ((u.fst.pair ((Fixed.num 0).pair u.snd)).pair
    ((Fixed.num 0).pair ((Fixed.int 0).pair fixed_nil)))
  exact q.thenFixed z (funds x₄)

end LayerOpening

end Track

end Timeline

end Uncut

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}
open Windows.Pending (fixed_start)
open Held (fixed_site)
namespace LayerOpening
variable (x₄ : ∀ i, LayerOpening (A₃ i) (T i))

section

include x₄

theorem settings :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).options) T := by
  have h : Budget T := fun i => (x₄ i).one
  let X := fun i => (A₃ i).launch
  have y := Fixed.var (F:=F) (X:=Launch F)
  have w := y.fst.snd.fst
  have l := y.fst.snd.snd
  have z := y.snd.fst.fst.fst.fst.fst.fst
  have m := z.snd.inc (.num 1)
  have v := w.pair ((Fixed.num 2).times l)
  have a := (m.inc ((Fixed.num 3).times (w.inc (.num 1)))).pair l
  have g := m.pair z.fst
  have q := (w.asInt.paid X h).seq (paid_log F (fun i => (A₃ i).wide) h (fun i =>
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.log_lt_self _ (Nat.succ_ne_zero _)))).trans (x₄ i).length))
  have b := pay_order (A₃:=A₃) h
  exact (v.paid X h).pair ((a.paid X h).pair ((q.pair b).pair (g.paid X h)))

end

section

include x₄

theorem first_input (p : Relay.Scan F) :
    Paid F (fun i => (A₃ i).launch) (fun i => firstArgs ((A₃ i).film_layer p)) T := by
  have y := (Paid.input (F:=F) (a:=fun i => (A₃ i).launch) (T:=T)).snd.fst
  have q := (y.pair (initial_desk x₄).snd).seq
    (read_dock (funds x₄) (fun i => by
      rw [(x₄ i).sound.axes]
      exact (x₄ i).width))
  have b := settings x₄
  exact ((q.pair b.snd.snd.fst.fst).pair b.fst.snd).pair b.fst.fst

theorem start (h : LayerDirect g₃) (p : Relay.Scan F)
    (v : ∀ i, ((A₃ i).beginCost_layer p g₃:ℝ) ≤ T i) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).console_layer p g₃ 0) T := by
  have e (i : I) := first_direct_layer (p₁:=p) (a₃:=A₃ i) h
  have w := ((first_input x₄ p).seq (available g₃.first (fun i =>
    (Nat.cast_le.mpr (e i).2).trans (v i)))).congr (fun i => (e i).1)
  have q := Fixed.var (F:=F) (X:=Launch F)
  let X := fun i => (A₃ i).launch
  have r := (Fixed.int (F:=F) (X:=Launch F) 0).empty
  have l := (r.pair r).paid X (funds x₄)
  exact (settings x₄).pair (((Fixed.num 0).paid X (funds x₄)).pair
    ((q.snd.fst.paid X (funds x₄)).pair (l.pair ((initial_desk x₄).pair
      ((initial_row x₄ p).pair w)))))

end

end LayerOpening
end Track
end Timeline
end Uncut

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

theorem LayerSound.drain_one (v : a₃.LayerSound) (d : 0 < δ) : 1 ≤ a₃.drain δ :=
  (v.valid.ready le_rfl).budget d.le

open Windows.Pending (Ready)

theorem LayerSound.ready_end (v : a₃.LayerSound) :
    Ready a₃.high a₃.cols a₃.window (2*1) (a₃.frame a₃.stops).2.1 := by
  simpa only [frame,panel,history,Mass.replay] using v.valid.ready le_rfl

theorem materialize_layer (d : 0 < δ) (v : ∀ i, (A₃ i).LayerSound) :
    Paid F (fun i => (A₃ i).media) (fun i => (A₃ i).unload)
      (fun i => (A₃ i).drain δ) := by
  simp only [media,unload,drain_formula]
  have b := release' d (fun i => (A₃ i).media) (fun i => (v i).ready_end)
  simp only [media] at b
  exact b

theorem LayerSound.read_end (v : a₃.LayerSound) {i j : ℕ} (l : i < a₃.high) (r : j < a₃.cols) :
    a₃.unload i j = values a₃.tape a₃.grid (a₃.pos a₃.stops) i j := by
  have c : (a₃.frame a₃.stops).1 = (a₃.high,a₃.cols) := live_dim
  have b := (v.valid.preserve le_rfl).2
  rw [fetch_values] at b
  have l' : i < (a₃.frame a₃.stops).1.1 := by rw [c];exact l
  have r' : j < (a₃.frame a₃.stops).1.2 := by rw [c];exact r
  exact (emit_eq c (v.valid.stored le_rfl) (v.valid.ready le_rfl) l r).trans (b i l' j r')

end Track

end Timeline

end Uncut

end NR53.Phys

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

theorem execute_layer (v : ∀ i, LayerFull J (A₃ i)) (d : 0 < δ)
    (e : Relay.Performs p₁ c₀) (h : LayerDirect g₃) :
    Paid F (fun i => (A₃ i).console_layer p₁ g₃ 0)
      (fun i => (A₃ i).console_layer p₁ g₃ (A₃ i).stops)
      (fun i => (A₃ i).balance_layer J p₁ g₃ δ 0) := by
  let c := fun i => leftTime (A₃ i).start
  have q (i) : ClosedAt (A₃ i) (c i) := ⟨(v i).duration,fun _ => (v i).finished⟩
  have p := execute_capped_layer (fun i => (v i).recorded) c q d e h
  have f := Fixed.var (F:=F) (X:=Console F)
  exact ((f.pair f.snd.snd.fst.fst.fst.snd.snd.fst).paid _ (fun _ => balance_one_layer)).seq p

def actual_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (δ : ℝ) :=
  (a.opening:ℝ) + a.beginCost_layer p g + a.balance_layer J p g δ 0 + a.drain δ

def allowance_layer (a : Track F) (J : Issuer F) (g : LayerDevice F) (δ : ℝ) (c : ℕ) :=
  (a.opening:ℝ) + 1 + (a.stops:ℝ)*((a.wide+1:ℕ):ℝ) + a.areaCost δ +
    clockFee c a.high a.cols a.window a.stops + issueFee J a.wide a.top a.stops + a.scanBill_layer g

theorem actual_le_layer (d : 0 < δ) (v : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (g : LayerDevice F) :
    a₃.actual_layer J p₁ g δ ≤ a₃.allowance_layer J g δ c₀ := by
  have x := v.toLayerSound.boards d
  have a := v.toLayerSound.alarms e
  have b := Nat.cast_le (α:=ℝ) |>.mpr (generation_layer v e g)
  have s := Nat.cast_le (α:=ℝ) |>.mpr (scan_total_layer (g₃:=g) v e)
  rw [Nat.cast_sum] at b
  rw [Nat.cast_add,Nat.cast_sum] at s
  unfold actual_layer allowance_layer balance_layer charge_layer drain
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.sub_zero,zero_add] at x ⊢
  linarith only [x,a,b,s]

theorem covers_layer (d : 0 < δ) (v : LayerRecorded J a₃) :
    let t := a₃.actual_layer J p₁ g₃ δ
    LayerOpening a₃ t ∧ (a₃.beginCost_layer p₁ g₃:ℝ) ≤ t ∧
      a₃.balance_layer J p₁ g₃ δ 0 ≤ t ∧ a₃.drain δ ≤ t := by
  have b := balance_one_layer (J:=J) (g₃:=g₃) (a₃:=a₃) (δ:=δ) (p₁:=p₁) (i₀:=0)
  have x := v.toLayerSound.drain_one d
  have m : (0:ℝ) ≤ a₃.opening := Nat.cast_nonneg _
  have u : (0:ℝ) ≤ a₃.beginCost_layer p₁ g₃ := Nat.cast_nonneg _
  dsimp only [actual_layer]
  exact ⟨⟨v.toLayerSound,by linarith⟩,by linarith,by linarith,by linarith⟩

theorem through_layer (d : 0 < δ) (v : ∀ i, LayerFull J (A₃ i)) (e : Relay.Performs p₁ c₀)
    (h : LayerDirect g₃) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).reportAtEnd)
      (fun i => (A₃ i).allowance_layer J g₃ δ c₀) := by
  let T := fun i => (A₃ i).actual_layer J p₁ g₃ δ
  have a (i : I) := covers_layer (g₃:=g₃) (p₁:=p₁) d (v i).recorded
  have b := LayerOpening.start (fun i => (a i).1) h p₁ (fun i => (a i).2.1)
  have s := b.seq ((execute_layer v d e h).mono (fun i => (a i).2.2.1))
  have q := Paid.input (F:=F) (a:=fun i => (A₃ i).launch) (T:=T)
  have u := q.fst.fst.pair (q.fst.snd.snd.pair s.snd.snd.snd.snd.fst.snd)
  have f := u.seq ((materialize_layer d (fun i => (v i).toLayerSound)).mono (fun i => (a i).2.2.2))
  have y := s.snd.snd.fst.congr (fun i => congrArg thin (v i).complete)
  exact (y.pair f).mono (fun i => actual_le_layer d (v i).recorded e g₃)

end Track
end Timeline
end Uncut

end NR53.Phys

end
