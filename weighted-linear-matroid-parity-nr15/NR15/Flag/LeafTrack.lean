import NR15.Flag.LeafMiddle
import NR15.Flag.LeafDevice
import NR53.UncutScans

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

section
variable {u₁ : Alarm.Plan} {a₂ : Front.Drive F} {x₁ : Alarm.Relay.Order} {h₁ : Alarm.Relay.Status}

end

theorem clock_script_layer (d : Passage J R z P t Q l k₀ fee) (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    Relay.Script (dial z) (signals z) (reference z) (raw n z Q f) z Relay.clear 0 (count z k₀) k₀ :=
  make_script d.active (d.between x q g)

section

namespace Track
variable (a₃ : Track F)

structure LayerSound (a : Track F) : Prop where
  fit : Padding a.top a.wide a.high a.cols a.window
  base : ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin a.wide) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin a.wide)), Stacked R a.start P
  order : Layered a.wide a.start
  valid : LegalRun (fetch F) a.history 1
  price : ∀ δ : ℝ, 0 ≤ δ → Held.Online.plan δ (fetch F) a.history 1 ≤
    meterFee δ a.high a.cols a.window a.stops
  script : Relay.Script (dial a.start) (signals a.start) (reference a.start)
    (raw a.wide a.start a.tape a.grid) a.start Relay.clear 0 a.calls a.stops

end Track

theorem sound_layer {ρ : Mem ℕ} (d : Passage J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P) (o : Layered n z)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    (track z n K₀ N₀ s₀ k₀ Q f ρ).LayerSound := by
  have e : l = widthAt z.1.1.1.1.1.2 n k₀ := d.duration.2
  subst l
  obtain ⟨u,w,b,r₁⟩ := d.sizes x
  refine ⟨x,⟨U,H,inferInstance,D,R,P,y⟩,o,
    metered_run d.compare x.room (d.valid (x.start (f:=f))).1 r₁ x.fit,?_,
    clock_script_layer d (x.start (f:=f)) q g⟩
  intro δ h
  have v := metered_plan (B:=f) h x.room x.fit u w b r₁ (fun _ a => (d.time a).2.le)
  rw [zero_add] at v
  exact v

end

namespace Track
variable {a₃ : Track F}

namespace LayerSound
variable (d₃ : a₃.LayerSound)
include d₃

theorem axes : a₃.start.1.1.1.1.1.1 = a₃.wide := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  exact y.root.data.length

theorem inside (h : i₀ < a₃.calls) :
    Held.Stored (a₃.snapshots i₀) a₃.capacity ∧
    Picture (a₃.snapshots i₀) (raw a₃.wide a₃.start a₃.tape a₃.grid i₀) := by
  have u : a₃.middle (phase a₃.start i₀) < a₃.pos a₃.stops := edge (phase_lt h)
  have e := (d₃.valid.preserve u.le).2
  rw [fetch_values] at e
  simp only [history,Mass.replay,metered_values] at e
  exact ⟨d₃.valid.stored u.le,e⟩

theorem clocks : Relay.Valid (initial a₃.start) (signals a₃.start) a₃.snapshots
    (reference a₃.start) a₃.capacity a₃.calls := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  have c := Relay.Script.checked (b₀:=initial a₃.start) d₃.script rfl rfl y
  intro i h
  obtain ⟨p,w⟩ := d₃.inside h
  apply allowed (c i (Nat.zero_le _) h) signal_route p w
  · change a₃.top+1 ≤ (a₃.snapshots i).1.1
    have s : (a₃.snapshots i).1.1 = a₃.high := congrArg Prod.fst live_dim
    rw [s];have := d₃.fit.rows;omega
  have s : (a₃.snapshots i).1.2 = a₃.cols := congrArg Prod.snd live_dim
  rw [s];exact d₃.fit.cols

theorem geometry : Pilot.Rectangle (initial a₃.start) a₃.high a₃.cols := by
  have y := d₃.fit.rows
  refine ⟨by omega,d₃.fit.fit,show a₃.top+1 ≤ a₃.high+1 by omega,?_⟩
  exact d₃.axes.trans_le ((Nat.le_succ _).trans d₃.fit.cols)

theorem result (e : Relay.Performs p₁ c₀) (l : i₀ < a₃.stops) :
    (a₃.row p₁ (i₀+1)).2.1 = elapsed (hopBack^[i₀] a₃.start) ∧
    Alarm.distinct (a₃.report p₁ i₀) ∧
    Front.Look.Output (dial a₃.start) (hopBack^[i₀] a₃.start) (a₃.report p₁ i₀) := by
  have u := d₃.clocks.reply e (pulse_lt l)
    (show Relay.tag (signals a₃.start (pulse a₃.start i₀)) = 2 by rw [at_pulse.1];rfl)
  rw [pulse_next,at_pulse.2] at u
  exact ⟨u.1,u.2.1,stage_shape,u.2.2⟩

end LayerSound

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

namespace LayerSound
variable (d₃ : a₃.LayerSound)
include d₃

theorem many : a₃.calls ≤ 2*a₃.cols*a₃.stops := by
  have r : period a₃.start = a₃.top+1+a₃.start.1.1.1.1.1.1+1 := rfl
  have x := d₃.fit.sub
  have y := d₃.fit.cols
  rw [d₃.axes] at r
  exact Nat.mul_le_mul_right _ (by omega)

theorem listing (e : Relay.Performs p₁ c₀) :
    Relay.listings p₁ (initial a₃.start) (signals a₃.start) a₃.snapshots a₃.calls ≤
      1728*(a₃.high*a₃.cols) := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  exact ((d₃.script.traced size).listings_layer d₃.clocks size y d₃.order e).trans
    ((Nat.mul_le_mul_left _ d₃.geometry.area).trans_eq (by ring))

theorem invoice (e : Relay.Performs p₁ c₀) :
    ∑ j ∈ range a₃.calls, a₃.bill p₁ j ≤
      (clockFee c₀ a₃.high a₃.cols a₃.window a₃.stops:ℝ) := by
  obtain ⟨U,H,v,D,R,P,y⟩ := d₃.base
  have q := (d₃.script.traced size).invoice_layer (c:=c₀) d₃.clocks size y d₃.order
  refine (d₃.clocks.bound e).trans (Nat.cast_le.mpr (q.trans ?_))
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add d₃.many ?_))
    (d₃.geometry.tariff (z:=1) d₃.fit.live)
  exact (Nat.mul_le_mul_left _ d₃.geometry.area).trans_eq (by ring)

end LayerSound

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

theorem LayerSound.dated (v : a₃.LayerSound) (e : Relay.Performs p₁ c₀) (h : i₀+k₀ ≤ a₃.stops) :
    Dated (hopBack^[i₀] a₃.start) (a₃.records p₁ i₀ k₀) := by
  induction k₀ generalizing i₀ with
  | zero => exact .nil
  | succ k ih =>
    have l : i₀ < a₃.stops := by omega
    rw [records]
    refine .cons (positive_steps v.script i₀ l) (v.result e l).2.2 ?_
    rw [← Function.iterate_succ_apply' hopBack i₀]
    exact ih (by omega)

theorem LayerSound.total (d : a₃.LayerSound) (e : Relay.Performs p₁ c₀) :
    ((a₃.records p₁ 0 a₃.stops).map Prod.fst).sum ≤ 1728*(a₃.high*a₃.cols) :=
  total_list.trans (d.listing e)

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

theorem Passage.boundary (d : Passage J R z P t Q l k₀ fee) (y : Stacked R z P)
    (x : Positioned n z v₀)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∀ i ≤ k₀, Picture v₁ (values Q f (widthAt z.1.1.1.1.1.2 n i)) →
      Held.Stored v₁ b₀ → z.1.1.1.1.1.2+1 ≤ v₁.1.1 → n+1 ≤ v₁.1.2 →
      Scope.Drawn b₀ (hopBack^[i] z).1.1 v₁ := by
  induction d generalizing v₀ f C M with
  | done =>
    intro i a
    obtain rfl := Nat.eq_zero_of_le_zero a
    rw [widthAt,zero_mul,values_zero]
    exact drawn y q g
  | @step _ _ _ _ _ z _ t _ _ _ _ e _ ih =>
    rintro (_|i) a p
    · rw [widthAt,zero_mul,values_zero] at p
      exact drawn y q g p
    have m : widthAt z.1.1.1.1.1.2 n (i+1) = e.size + widthAt z.1.1.1.1.1.2 n i := by
      rw [width_succ,add_comm,e.length];rfl
    rw [m,second_values] at p
    rw [Function.iterate_succ_apply]
    obtain ⟨_,_,u,⟨M',c⟩,h,_⟩ := J.correct_layer (t:=t) e.seen q g e.cut e.source e.known e.order x
    exact ih e.seen.next u c h i (by omega) p

namespace Timeline

structure LayerExposed (a : Track F) : Prop extends a.LayerSound where
  shown : ∀ i ≤ a.stops, Scope.Drawn a.capacity (hopBack^[i] a.start).1.1 (a.frame i)

theorem expose_layer {ρ : Mem ℕ} (d : Passage J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P) (o : Layered n z)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    LayerExposed (track z n K₀ N₀ s₀ k₀ Q f ρ) := by
  have a := sound_layer (ρ:=ρ) d x y o q g
  refine ⟨a,?_⟩
  intro i h
  have u := Track.cut_le h
  have r := (a.valid.preserve u).2
  rw [fetch_values] at r
  simp only [Track.history,Mass.replay,metered_values,track] at r
  apply d.boundary y (x.start (f:=f)) q g i h r (a.valid.stored u)
  · rw [live_dim]
    change z.1.1.1.1.1.2 + 1 ≤ K₀
    have := x.rows;omega
  rw [live_dim];exact x.cols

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

def packet_layer (a : Track F) (i : ℕ) :=
  let z := hopBack^[i] a.start
  (dock z.1.1 (a.frame i),fullHeads a.wide z)
def film_layer (a : Track F) (p : Relay.Scan F) : Film F :=
  ((a.wide,a.capacity),(logFactor a.wide,a.ranking),a.packet_layer,a.instant p)

theorem exhibits_layer (x : LayerExposed a₃) (h : i₀ ≤ a₃.stops) :
    Exhibit (a₃.film_layer p₁) i₀ (hopBack^[i₀] a₃.start) :=
  ⟨_,x.shown i₀ h,rfl⟩

theorem scenes_layer (x : LayerExposed a₃) (e : Relay.Performs p₁ c₀) (h : i₀+k₀ ≤ a₃.stops) :
    LayerPlays (a₃.film_layer p₁) i₀ (hopBack^[i₀] a₃.start) (a₃.records p₁ i₀ k₀) := by
  induction k₀ generalizing i₀ with
  | zero => exact .done (exhibits_layer x (by omega))
  | succ k ih =>
    have l : i₀ < a₃.stops := by omega
    rw [records]
    refine .step (exhibits_layer x l.le) rfl
      (Prod.ext (x.result e l).1 rfl) ?_
    rw [← Function.iterate_succ_apply' hopBack i₀]
    exact ih (by omega)

theorem starts_layer (x : LayerExposed a₃) (e : Relay.Performs p₁ c₀) :
    LayerPlays (a₃.film_layer p₁) 0 a₃.start (a₃.records p₁ 0 a₃.stops) ∧
    Dated a₃.start (a₃.records p₁ 0 a₃.stops) :=
  ⟨scenes_layer x e (by omega),x.toLayerSound.dated (i₀:=0) (k₀:=a₃.stops) e (by omega)⟩

theorem ends_on_layer (x : LayerExposed a₃) (h : i₀ ≤ a₃.stops) :
    tick^[i₀] a₃.start = hopBack^[i₀] a₃.start := by
  induction i₀ with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    exact ite_eq_right (positive_steps x.script i h).ne'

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

structure LayerEntry (n : ℕ) (z : Cabinet F) (base : Mem ℕ) : Prop where
  positive : 0 < leftTime z
  depth : ∀ i : Fin n, TrueDepth (piles n z i)
  priority : Numbering n base ∧ ∀ pivot, FitsAt n z base pivot (leftTime z)

def scanBill_layer (a : Track F) (g : LayerDevice F) :=
  (a.capacity+1)*scanUnits a.wide g.rate (eventBudget a.wide a.start a.high a.cols a.stops)

theorem scans_layer (x : LayerExposed a₃) (e : Relay.Performs p₁ c₀) (b : LayerEntry a₃.wide a₃.start a₃.ranking)
    (g : LayerDevice F) :
    (∀ i ≤ a₃.stops, Denotes (hopBack^[i] a₃.start) a₃.wide
        (g.runAll.run (a₃.film_layer p₁,i)).1) ∧
    (g.runAll.run (a₃.film_layer p₁,a₃.stops)).2 ≤ a₃.scanBill_layer g := by
  obtain ⟨U,H,u,D,R,P,y⟩ := x.base
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨w⟩ := y.inspect b.positive
  obtain ⟨l,d⟩ := starts_layer x e
  have h := w.fits_mono (w.seed_steps b.priority.1 (b.priority.2 false)
    (b.priority.2 true)) (w.dated_length d)
  have f : Formed a₃.wide (a₃.film_layer p₁) := ⟨rfl,rfl⟩
  constructor
  · intro i r
    rw [← ends_on_layer x r]
    exact w.show_prefix_layer g f l d h i (by rwa [rec_len])
  obtain ⟨j,v,_,c⟩ := w.playback_layer g f l d h
  unfold scanBill_layer
  rw [← rec_len (a₃:=a₃) (p₁:=p₁) (i₀:=0) (k₀:=a₃.stops)]
  refine c.trans (spent_events_layer g _ _ _ _ a₃.high a₃.cols a₃.start ?_)
  have r := (w.checked_total x.order v).trans (units_mono _ _ (Nat.add_le_add_right
    (Nat.add_le_add le_rfl (x.toLayerSound.total e)) _))
  exact (Nat.add_le_add r (w.full_side g.g x.order a₃.high a₃.cols _)).trans_eq
    (add_mul _ _ _).symm

end Track

end Timeline

end Uncut

end NR53.Phys

end
