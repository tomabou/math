import NR15.Flag.LeafTrack
import NR53.UncutTwoLoops
import NR53.UncutAlarmStep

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

section
variable {s₁ s₂ : Pocket F}

end

section
open Timeline.Track (heads)
variable {z' : Cabinet F} {s₁ s₂ : Pocket F}

theorem Faithful.step_layer (e : Bunch R z P) (r : e.head = heads n z)
    (v : Faithful J n (hopBack z) (t+1) Q k₀) :
    Faithful J n z t (stitch (e.tape J t) e.size Q) (k₀+1) := by
  rintro (_|i) h s a b
  · constructor
    · intro j l
      have k : j < e.size := by rw [e.length];exact l
      rw [widthAt,zero_mul,zero_add,stitch,ite_eq_left k,Bunch.tape,r,
        J.same (v₁:=b) e.cut (show Denotes z n s from a)]
      rfl
    have u := J.fee (t:=t) (r₀:=heads n z) e.seen a b
    rw [span_eq (show Denotes z n s from a)] at u
    exact u
  rw [Function.iterate_succ_apply] at a ⊢
  have d := v i (by omega) s a b
  rw [show t+(i+1) = t+1+i by omega]
  refine ⟨?_,d.2⟩
  intro j l
  have g : widthAt z.1.1.1.1.1.2 n (i+1)+j =
      e.size + (widthAt (hopBack z).1.1.1.1.1.2 n i+j) := by
    rw [width_succ,e.length]
    change widthAt z.1.1.1.1.1.2 n i + 2*half z.1.1.1.1.1.2 n + j =
      2*half z.1.1.1.1.1.2 n + (widthAt z.1.1.1.1.1.2 n i+j)
    omega
  rw [g,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  exact d.1 _ l

theorem finite_sequence_layer (J : Issuer F) (x : Walk R z P z') (o : Layered n z) (t : ℕ) :
    ∃ Q l k f, Passage J R z P t Q l k f ∧ Faithful J n z t Q k ∧ hopBack^[k] z = z' := by
  induction x generalizing t with
  | stop => exact ⟨fun _ => idleAt F 0 true,0,0,0,.done,fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | @step _ _ _ _ _ z _ _ w _ ih =>
    obtain ⟨s,a⟩ := reference_map w.state.root.data.length
    let e : Bunch _ z _ := ⟨w,Held.Online.init 0 0 (fun _ _ => 0),s,heads n z,a,
      fun i => tab_in _ _ i.isLt,o⟩
    obtain ⟨Q,l,k,f,u,v,d⟩ := ih (o.hop w) (t+1)
    refine ⟨_,_,_,_,Passage.step e u,Faithful.step_layer e rfl v,?_⟩
    rw [Function.iterate_succ_apply];exact d

end

namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
open Track (heads)

structure LayerFull (J : Issuer F) (a : Track F) : Prop extends LayerExposed a where
  entry : Track.LayerEntry a.wide a.start a.ranking
  commands : Faithful J a.wide a.start 0 a.tape a.stops
  mass : bulks a.tape (a.pos a.stops) ≤ 20*(a.top+1)
  complete : hopBack^[a.stops] a.start = conclude a.start

variable {a₃ : Track F}

namespace LayerFull
variable (u₃ : LayerFull J a₃)
include u₃

theorem finished : leftTime (hopBack^[a₃.stops] a₃.start) = 0 := by
  rw [u₃.complete]
  obtain ⟨U,H,v,D,R,P,y⟩ := u₃.base
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  exact (Front.walk y).finished.1

theorem duration : a₃.stops ≤ leftTime a₃.start := by
  have h (i : ℕ) (l : i ≤ a₃.stops) :
      i + leftTime (hopBack^[i] a₃.start) ≤ leftTime a₃.start := by
    induction i with
    | zero => simp
    | succ i ih =>
      have r := ih (by omega)
      rw [Function.iterate_succ_apply',Look.spent]
      have a := Track.positive_steps u₃.script i l
      have s := u₃.clocks (pulse _ i) (pulse_lt l)
      rw [at_pulse.1,at_pulse.2] at s
      have p : 0 < elapsed (hopBack^[i] a₃.start) :=
        (show Relay.Movable _ _ _ _ _ _ from s).positive
      omega
  exact (Nat.le_add_right _ _).trans (h _ le_rfl)

end LayerFull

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

theorem LayerSound.alarms (x : a₃.LayerSound) (e : Relay.Performs p₁ c₀) :
    ∑ j ∈ Finset.range a₃.stops, a₃.alarmCost p₁ j ≤
      (clockFee c₀ a₃.high a₃.cols a₃.window a₃.stops:ℝ) := by
  unfold alarmCost count
  simp_rw [Nat.mul_comm (period a₃.start)]
  rw [sum_parts,Nat.mul_comm a₃.stops]
  exact x.invoice e

theorem LayerSound.boards (x : a₃.LayerSound) (d : 0 < δ) :
    (∑ i ∈ Finset.range a₃.stops, (a₃.frontCost δ i + a₃.backCost δ i)) +
      Held.Online.terminal δ (fetch F) a₃.history 1 ≤ a₃.areaCost δ := by
  have e := (x.valid.tally δ).trans (x.price _ d.le)
  unfold frontCost backCost middle midpoint pos length widthAt
  simp_rw [part_sum]
  rw [sum_parts]
  exact e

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

theorem single_job_layer (e : Relay.Performs p₁ c₀) (x : ∀ i, (A₃ i).LayerSound)
    (l : ∀ i, j₃ i < (A₃ i).calls) :
    Paid F (fun i => (A₃ i).doJob p₁ (j₃ i))
      (fun i => (A₃ i).journal p₁ (j₃ i+1)) (fun i => (A₃ i).bill p₁ (j₃ i)) := by
  have g (i) :
      Sized ((A₃ i).doJob p₁ (j₃ i)).1.1 ∧
      Alarm.Fits ((A₃ i).doJob p₁ (j₃ i)).1.1
        (Relay.tariff ((A₃ i).doJob p₁ (j₃ i)).1.1 (A₃ i).capacity:ℝ) := by
    obtain ⟨_,y,_⟩ := (x i).clocks.account e (l i).le
    exact ⟨y.size,y.fits⟩
  exact (Relay.serve_paid (a₁:=fun i => (A₃ i).doJob p₁ (j₃ i))
    (w₁:=fun i => (A₃ i).capacity) p₁ (fun i => (g i).1) (fun i => (g i).2)).congr
    (fun i => Relay.record_step.symm)

theorem alarm_loop_layer (e : Relay.Performs p₁ c₀) (x : ∀ i, (A₃ i).LayerSound)
    (u : ∀ i, j₃ i < (A₃ i).stops) :
    Paid F (fun i => (A₃ i).alarmInput p₁ (j₃ i))
      (fun i => (A₃ i).row p₁ (j₃ i+1))
      (fun i => (A₃ i).alarmCost p₁ (j₃ i)) := by
  let X := fun i => (A₃ i).alarmInput p₁ (j₃ i)
  let h := fun i => count (A₃ i).start (j₃ i)
  let m := fun i => period (A₃ i).start
  let U := fun i j => (A₃ i).bill p₁ (h i+j)
  let s := fun i j => (A₃ i).journal p₁ (h i+j)
  let T := fun i => (A₃ i).alarmCost p₁ (j₃ i)
  have c : Budget T := fun i => alarm_one (u i)
  have r := Fixed.var (F:=F) (X:=AlarmInput F)
  have a : Paid F X m T :=
    ((r.fst.fst.inc r.fst.snd).inc (Fixed.num 1)).paid X c
  have b : Paid F X (fun i => s i (m i)) T := by
    apply Paid.amortized (s:=s) (U:=U) c (fun _ _ _ => Relay.fee_one ..) 1
      (fun _ => by rw [Nat.cast_one,one_mul];exact le_rfl) a Paid.input.snd.snd.snd
    let W := fun i : Tick m => ((X i.1,i.2.val),s i.1 i.2.val)
    have t : Budget (fun i : Tick m => U i.1 i.2.val) := fun _ => Relay.fee_one ..
    have k := (task_fixed.paid W t).congr
      (f:=fun i => (A₃ i.1).doJob p₁ (h i.1+i.2.val)) (fun i => task_eq i.2.isLt)
    have l (i : Tick m) : h i.1+i.2.val < (A₃ i.1).calls :=
      (Nat.add_lt_add_left i.2.isLt _).trans_le (in_alarm (u i.1))
    exact k.seq ((single_job_layer e (fun i : Tick m => x i.1) l).congr (fun i =>
      congrArg ((A₃ i.1).journal p₁) (Nat.add_assoc _ _ _)))
  exact b.congr (fun i => congrArg ((A₃ i).journal p₁) count_succ.symm)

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

theorem accepts_layer (x : a₃.LayerSound) (l : i₀ < a₃.pos a₃.stops) :
    Admits (a₃.panel i₀) (metered a₃.tape i₀) := by
  have u := x.valid.admits l
  rw [message] at u
  exact u

theorem board_one_layer (d : 0 < δ) (x : ∀ i, (A₃ i).LayerSound)
    (u : ∀ i, j₃ i < (A₃ i).pos (A₃ i).stops) :
    Paid F (fun i => (A₃ i).delivery (j₃ i))
      (fun i => (A₃ i).desk (j₃ i+1)) (fun i => (A₃ i).cell δ (j₃ i)) := by
  let y := fun i => (A₃ i).delivery (j₃ i)
  let T := fun i => (A₃ i).cell δ (j₃ i)
  have c : Budget T := fun _ => one_price
  have p := Fixed.var (F:=F) (X:=BoardOne F)
  have v₁ := fixed_retag p.snd.fst.fst p.fst.snd
  have v₂ := fixed_afterCount p.snd.fst.fst p.fst.snd
  have a := Held.Online.issue_paid (x:=y) d p.snd.snd p.fst.fst p.snd.fst.snd v₁
    (fun i => (x i).valid.stored (i:=j₃ i) (u i).le)
    (fun i => accepts_layer (x i) (u i))
    (fun i => (x i).valid.full (i:=j₃ i) (u i).le ((x i).valid.stored (u i).le))
  have h := a.mono (U:=T) (fun i => Pilot.actual_charge
    (x:=(A₃ i).history) (i:=j₃ i) (c:=1) (δ:=δ))
  have v := Windows.Pending.fixed_stamp p.fst.fst (fixed_marker v₁)
  apply (((v₂.pair v).paid y c).pair h.snd).congr
  intro i
  refine Prod.ext (Prod.ext (count_next (A₃ i).tape (j₃ i)).symm
    (Pilot.next_stamp (x:=(A₃ i).history) (i:=j₃ i))) ?_
  have z := congrArg Prod.snd (Pilot.delivery (x:=(A₃ i).history) (x i).valid (u i))
  exact z

theorem board_loop_layer (d : 0 < δ) (x : ∀ i, (A₃ i).LayerSound)
    (u : ∀ i, j₃ i + (A₃ i).length ≤ (A₃ i).pos (A₃ i).stops)
    (p : ∀ i, ∀ j < (A₃ i).length, (A₃ i).tape (j₃ i + j) = q₃ i j) :
    Paid F (fun i => (A₃ i).batch (j₃ i) (q₃ i))
      (fun i => (A₃ i).desk (j₃ i+(A₃ i).length))
      (fun i => partSum ((A₃ i).cell δ) (j₃ i) (A₃ i).length) := by
  let T := fun i => partSum ((A₃ i).cell δ) (j₃ i) (A₃ i).length
  have t : Budget T := fun i => positive_sum _ _ _ _ (A₃ i).positive (u i) (fun _ _ => one_price)
  let m := fun i => (A₃ i).length
  let K := Tick m
  let w := fun i j => (A₃ i).cell δ (j₃ i+j)
  apply Paid.amortized (n:=m) (s:=fun i j => (A₃ i).desk (j₃ i+j)) (U:=w) t
    (fun _ _ _ => one_price) 1 (fun i => by rw [Nat.cast_one,one_mul];exact le_rfl)
    Paid.input.fst.fst Paid.input.snd.snd
  let Y := fun i : K => (((A₃ i.1).batch (j₃ i.1) (q₃ i.1),i.2.val),
    (A₃ i.1).desk (j₃ i.1+i.2.val))
  have q := Fixed.var (F:=F) (X:=(Segment F × ℕ) × Desk F)
  have b := (q.fst.fst.fst.snd.pair (q.fst.fst.snd.fst.get q.fst.snd)).pair q.snd
  have a : Budget (fun i : K => w i.1 i.2.val) := fun _ => one_price
  have e := (b.paid Y a).congr (f:=fun i => (A₃ i.1).delivery (j₃ i.1+i.2.val)) (by
    intro i;unfold delivery;rw [p _ _ i.2.isLt];rfl)
  have l (i : K) : j₃ i.1+i.2.val < (A₃ i.1).pos (A₃ i.1).stops :=
    (Nat.add_lt_add_left i.2.isLt _).trans_le (u i.1)
  exact e.seq ((board_one_layer d (fun i : K => x i.1) l).congr (fun i =>
    congrArg (A₃ i.1).desk (Nat.add_assoc _ _ _)))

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
variable {a₃ : Track F} {g₃ : LayerDevice F} {a₄ : Film F} {s₃ : Pocket F}

structure LayerDirect (g : LayerDevice F) : Prop where
  first : ∀ a, (g.first.run (firstArgs a)).1 = (g.input.run a).1 ∧
    (g.first.run (firstArgs a)).2 ≤ (g.input.run a).2
  next : ∀ a, (g.step.run (stepArgs a)).1 = (g.action.run a).1 ∧
    (g.step.run (stepArgs a)).2 ≤ (g.action.run a).2

theorem direct_layer (F : Type) [Field F] [DecidableEq F] : ∃ g : LayerDevice F, LayerDirect g := by
  obtain ⟨g⟩ := engine_layer F
  obtain ⟨A,p,h⟩ := first_fixed (F:=F)
  obtain ⟨B,q,f⟩ := step_fixed (F:=F)
  let e : LayerDevice F := by
    exact ⟨g,.seq p g.first,.seq q g.step,A+B,by
      intro a z t y
      unfold Returns at *
      refine ⟨(p.run a).2+t,?_,by have : (p.run a).2 ≤ A := (h a).2;omega⟩
      simp only [Code.run,(h a).1,y],by
      intro a z t y
      unfold Returns at *
      refine ⟨(q.run a).2+t,?_,by have : (q.run a).2 ≤ B := (f a).2;omega⟩
      simp only [Code.run,(f a).1,y]⟩
  refine ⟨e,?_⟩
  constructor
  · intro a
    change (g.first.run (firstArgs a)).1 = ((p.seq g.first).run a).1 ∧
      (g.first.run (firstArgs a)).2 ≤ ((p.seq g.first).run a).2
    simp only [Code.run,(h a).1]
    exact ⟨trivial,Nat.le_add_left _ _⟩
  intro a
  change (g.step.run (stepArgs a)).1 = ((q.seq g.step).run a).1 ∧
    (g.step.run (stepArgs a)).2 ≤ ((q.seq g.step).run a).2
  simp only [Code.run,(f a).1]
  exact ⟨trivial,Nat.le_add_left _ _⟩

def reading_layer (g : LayerDevice F) (a : Film F) (i : ℕ) := g.runAll.run (a,i)
def readingStep_layer (g : LayerDevice F) (a : Film F) (i : ℕ) :=
  g.action.run ((a,i),(reading_layer g a i).1)

theorem initial_eq_layer :
    reading_layer g₃ a₄ 0 = ((g₃.input.run a₄).1,(g₃.input.run a₄).2+1) := by
  simp only [reading_layer,LayerDevice.runAll,Code.run,iterations,zero_add]

theorem step_eq_layer : reading_layer g₃ a₄ (i₀+1) =
    ((readingStep_layer g₃ a₄ i₀).1,(reading_layer g₃ a₄ i₀).2 + ((readingStep_layer g₃ a₄ i₀).2+2)) := by
  simp only [readingStep_layer,reading_layer,LayerDevice.runAll,Code.run,iterations,zero_add,add_assoc]

theorem account_eq_layer :
    (reading_layer g₃ a₄ k₀).2 =
      (reading_layer g₃ a₄ 0).2 + ∑ i ∈ Finset.range k₀, ((readingStep_layer g₃ a₄ i).2+2) := by
  induction k₀ with
  | zero => simp
  | succ k h =>
    rw [step_eq_layer,sum_range_succ]
    dsimp only
    rw [h,add_assoc]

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

structure LayerRecorded (J : Issuer F) (a : Track F) : Prop extends LayerExposed a where
  entry : Track.LayerEntry a.wide a.start a.ranking
  commands : Faithful J a.wide a.start 0 a.tape a.stops
  mass : bulks a.tape (a.pos a.stops) ≤ 20*(a.top+1)

theorem LayerFull.recorded {a : Track F} (v : LayerFull J a) : LayerRecorded J a :=
  ⟨v.toLayerExposed,v.entry,v.commands,v.mass⟩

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

def stored_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) :=
  (reading_layer g (a.film_layer p) i).1
def advanceCost_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) :=
  (readingStep_layer g (a.film_layer p) i).2 + 2
def beginCost_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) :=
  (reading_layer g (a.film_layer p) 0).2
def stepArg_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) :=
  stepArgs ((a.film_layer p,i),a.stored_layer p g i)

theorem first_direct_layer (h : LayerDirect g₃) :
    (g₃.first.run (firstArgs (a₃.film_layer p₁))).1 = a₃.stored_layer p₁ g₃ 0 ∧
    (g₃.first.run (firstArgs (a₃.film_layer p₁))).2 ≤ a₃.beginCost_layer p₁ g₃ := by
  rw [stored_layer,beginCost_layer,initial_eq_layer]
  exact ⟨(h.first _).1,(h.first _).2.trans (Nat.le_succ _)⟩

theorem next_direct_layer (h : LayerDirect g₃) :
    (g₃.step.run (a₃.stepArg_layer p₁ g₃ i₀)).1 = a₃.stored_layer p₁ g₃ (i₀+1) ∧
    (g₃.step.run (a₃.stepArg_layer p₁ g₃ i₀)).2 ≤ a₃.advanceCost_layer p₁ g₃ i₀ := by
  have r := h.next ((a₃.film_layer p₁,i₀),a₃.stored_layer p₁ g₃ i₀)
  rw [stored_layer,step_eq_layer]
  exact ⟨r.1,r.2.trans (Nat.le_add_right _ _)⟩

theorem reconstructed_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (l : i₀ ≤ a₃.stops) :
    Denotes (a₃.states i₀) a₃.wide (a₃.stored_layer p₁ g₃ i₀) :=
  (scans_layer u.toLayerExposed e u.entry g₃).1 i₀ l

theorem scan_total_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) :
    a₃.beginCost_layer p₁ g₃ +
      (∑ i ∈ Finset.range a₃.stops, a₃.advanceCost_layer p₁ g₃ i) ≤ a₃.scanBill_layer g₃ := by
  unfold beginCost_layer advanceCost_layer
  rw [← account_eq_layer]
  exact (scans_layer u.toLayerExposed e u.entry g₃).2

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

def frontArg_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) : ToClock F :=
  (i,control (a.states i) (a.frame i) (a.stored_layer p g i))

def backArg_layer (a : Track F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) : FromClock F :=
  ((i,backInput (a.states i) (a.frame i) (a.stored_layer p g i) (heads a.wide (a.states i))),
    owners (hopBack (a.states i)))

def issuance_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) :=
  (J.request.run (a.frontArg_layer p g i)).2 + (J.resume.run (a.backArg_layer p g i)).2

def joined_layer (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : LayerDevice F) (i : ℕ) :=
  stitch (J.request.run (a.frontArg_layer p g i)).1 a.length (J.resume.run (a.backArg_layer p g i)).1

theorem issue_eq_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : LayerDevice F) :
    (∀ j < 2*a₃.length, a₃.tape (a₃.pos i₀+j) = a₃.joined_layer J p₁ g i₀ j) ∧
    a₃.issuance_layer J p₁ g i₀ ≤
      J.C*((8+bulks (a₃.joined_layer J p₁ g i₀) (2*a₃.length))*(a₃.wide+2)) := by
  have r := reconstructed_layer (g₃:=g) u e h.le
  have y := u.commands i₀ h _ r (a₃.frame i₀)
  simp only [Nat.zero_add] at y
  have m : (a₃.states i₀).1.1.1.1.1.2 = a₃.top := congrArg Prod.snd (dims _ _)
  have k := leading_eq (v₀:=a₃.frame i₀) r
  rw [m] at k
  have z : a₃.joined_layer J p₁ g i₀ = J.commands i₀ (a₃.states i₀) (a₃.frame i₀)
      (a₃.stored_layer p₁ g i₀) (heads a₃.wide (a₃.states i₀)) := by
    unfold joined_layer length
    rw [← k]
    rfl
  rw [z]
  exact y

theorem front_segment_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : LayerDevice F) : ∀ j < a₃.length, a₃.tape (a₃.pos i₀+j) =
      (J.request.run (a₃.frontArg_layer p₁ g i₀)).1 j := by
  intro j l
  rw [(issue_eq_layer u e h g).1 _ (by omega),joined_layer,stitch,ite_eq_left l]

theorem back_segment_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : LayerDevice F) : ∀ j < a₃.length, a₃.tape (a₃.middle i₀+j) =
      (J.resume.run (a₃.backArg_layer p₁ g i₀)).1 j := by
  intro j l
  rw [show a₃.middle i₀ = a₃.pos i₀ + a₃.length by rfl,Nat.add_assoc,
    (issue_eq_layer u e h g).1 _ (by omega),joined_layer,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem accrued_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (g : LayerDevice F) :
    ∑ i ∈ Finset.range a₃.stops, bulks (a₃.joined_layer J p₁ g i) (2*a₃.length) ≤ 20*(a₃.top+1) := by
  let q := fun i => if Held.Online.tag (a₃.tape i) = 0 then 1 else 0
  have h := sum_parts q (2*a₃.length) a₃.stops
  refine le_trans (b:=∑ i ∈ Finset.range a₃.stops, partSum q (i*(2*a₃.length)) (2*a₃.length)) ?_
    (h.le.trans ?_)
  · exact le_of_eq (sum_congr rfl fun i x =>
      bulk_slice _ _ _ _ (issue_eq_layer u e (mem_range.mp x) g).1)
  have b := bulk_slice a₃.tape a₃.tape 0 (a₃.pos a₃.stops) (by intro i _;rw [zero_add])
  simp only [partSum,zero_add] at b
  exact b.symm.trans_le u.mass

theorem generation_layer (u : LayerRecorded J a₃) (e : Relay.Performs p₁ c₀) (g : LayerDevice F) :
    ∑ i ∈ Finset.range a₃.stops, a₃.issuance_layer J p₁ g i ≤
      issueFee J a₃.wide a₃.top a₃.stops := by
  apply (sum_le_sum fun i x => (issue_eq_layer u e (mem_range.mp x) g).2).trans
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    Nat.mul_comm a₃.stops 8]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (accrued_layer u e g)))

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

theorem run_before_layer (d : 0 < δ) (e : Relay.Performs p₁ c₀) (v : ∀ i, LayerRecorded J (A₃ i))
    (l : ∀ i, j₃ i < (A₃ i).stops) (g : LayerDevice F) :
    Paid F (fun i => (A₃ i).batch ((A₃ i).pos (j₃ i)) (J.request.run ((A₃ i).frontArg_layer p₁ g (j₃ i))).1)
      (fun i => (A₃ i).desk ((A₃ i).middle (j₃ i)))
      (fun i => (A₃ i).frontCost δ (j₃ i)) :=
  board_loop_layer d (fun i => (v i).toLayerSound) (fun i => in_front (l i)) (fun i => front_segment_layer (v i) e (l i) g)

theorem run_after_layer (d : 0 < δ) (e : Relay.Performs p₁ c₀) (v : ∀ i, LayerRecorded J (A₃ i))
    (l : ∀ i, j₃ i < (A₃ i).stops) (g : LayerDevice F) :
    Paid F (fun i => (A₃ i).batch ((A₃ i).middle (j₃ i)) (J.resume.run ((A₃ i).backArg_layer p₁ g (j₃ i))).1)
      (fun i => (A₃ i).desk ((A₃ i).pos (j₃ i+1)))
      (fun i => (A₃ i).backCost δ (j₃ i)) :=
  (board_loop_layer d (fun i => (v i).toLayerSound) (fun i => in_back (l i))
    (fun i => back_segment_layer (v i) e (l i) g)).congr (fun i => congrArg (A₃ i).desk (mid_next _ _))

end Track

end Timeline

end Uncut

end NR53.Phys

end
