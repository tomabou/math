import NR53.UncutMiddle
import NR53.UncutScenes
import NR53.StackWalk
import NR53.UncutScans

/-! All pockets which reconstruct the same control map lead to identical issued commands. The table in the dock affects the scan but never substitutes a numerical test for the issuer. -/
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

section
variable {s₁ s₂ : Pocket F}

theorem labels_same (x : Denotes z n s₁) (y : Denotes z n s₂) :
    labels (control z v₀ s₁) = labels (control z v₁ s₂) := by
  have z' : physicalKey (control z v₀ s₁) = physicalKey (control z v₁ s₂) := by
    funext i;rw [physicalKey,physicalKey,reduced_eq x,reduced_eq y]
  rw [labels,labels,z',reduced_eq x,reduced_eq y]

theorem request_same (x : Denotes z n s₁) (y : Denotes z n s₂) :
    requestTape t (control z v₀ s₁) = requestTape t (control z v₁ s₂) := by
  have h : entering (control z v₀ s₁) = entering (control z v₁ s₂) := by
    funext i
    simp only [entering,moves,enterAt,reduced_eq x,reduced_eq y]
  simp only [requestTape,beforePart,cutSize,inwardSteps,localCols,localRows,modes,
    labels_same (v₁:=v₁) x y,h,reduced_eq x,reduced_eq y]
  rfl

theorem resume_same (x : Denotes z n s₁) (y : Denotes z n s₂) :
    resumeTape t (backInput z v₀ s₁ r₀) p₀ = resumeTape t (backInput z v₁ s₂ r₀) p₀ := by
  have h : leaving (backInput z v₀ s₁ r₀) = leaving (backInput z v₁ s₂ r₀) := by
    funext i
    simp only [leaving,moves,dropAt,backInput,reduced_eq x,reduced_eq y]
  rw [resumeTape,resumeTape,outwardSteps,outwardSteps,h]
  simp only [backInput,afterPart,stops,localCols,localRows,modes,labels_same (v₁:=v₁) x y,
    reduced_eq x,reduced_eq y]

theorem leading_eq (x : Denotes z n s₁) :
    leading (control z v₀ s₁) = half z.1.1.1.1.1.2 n := by
  unfold leading cutSize half
  rw [stops_eq x,(local_eq x v₀).2];omega

theorem trailing_eq (x : Denotes z n s₁) :
    trailing (control z v₀ s₁) = half z.1.1.1.1.1.2 n := by
  unfold trailing cutSize half
  rw [stops_eq x,(local_eq x v₀).2];omega

theorem Issuer.before_same (J : Issuer F) (x : Denotes z n s₁) (y : Denotes z n s₂) :
    (J.request.run (t,control z v₀ s₁)).1 = (J.request.run (t,control z v₁ s₂)).1 := by
  rw [(J.left _ _).1,(J.left _ (control z v₁ s₂)).1,leading_eq x,leading_eq y,
    request_same (v₁:=v₁) x y]

theorem Issuer.after_same (J : Issuer F) (x : Denotes z n s₁) (y : Denotes z n s₂) :
    (J.resume.run ((t,backInput z v₀ s₁ r₀),p₀)).1 =
      (J.resume.run ((t,backInput z v₁ s₂ r₀),p₀)).1 := by
  rw [(J.right _ _ _).1,(J.right _ (backInput z v₁ s₂ r₀) _).1,resume_same (v₁:=v₁) x y]
  change densify (trailing (control z v₀ s₁)) _ = densify (trailing (control z v₁ s₂)) _
  rw [trailing_eq x,trailing_eq y]

theorem Issuer.same (J : Issuer F) (x : Denotes z n s₁) (y : Denotes z n s₂) :
    J.commands t z v₀ s₁ r₀ = J.commands t z v₁ s₂ r₀ := by
  unfold commands issued
  rw [J.after_same (v₁:=v₁) x y]
  simp only [backInput,leading_eq x,leading_eq y,J.before_same (v₁:=v₁) x y]

theorem reference_map (e : z.1.1.1.1.1.1 = n) :
    ∃ s, Denotes z n s :=
  ⟨_,denotes (z:=(Front.Look.setup z n (logFactor n),default,default)) e rfl⟩

end

/-! Use the finite cabinet walk to specify a mathematical stream. The projection is independent of the proof-side choice of a reconstructed pocket. Any actual pocket with the required fields produces the same instructions. -/
section
open Timeline.Track (heads)
variable {z' : Cabinet F} {s₁ s₂ : Pocket F}

def Faithful (J : Issuer F) (n : ℕ) (z : Cabinet F) (t : ℕ) (Q : Tape F) (k : ℕ) :=
  let m := z.1.1.1.1.1.2
  ∀ i < k, ∀ s, Denotes (hopBack^[i] z) n s → ∀ v,
    let a := hopBack^[i] z
    let r := heads n a
    let q := J.commands (t+i) a v s r
    (∀ j < 2*half m n, Q (widthAt m n i+j) = q j) ∧
    J.used (t+i) a v s r ≤ J.C*((8+bulks q (2*half m n))*(n+2))

theorem Faithful.step (e : Batch R z P) (r : e.head = heads n z)
    (v : Faithful J n (hopBack z) (t+1) Q k₀) :
    Faithful J n z t (stitch (e.tape J t) e.size Q) (k₀+1) := by
  rintro (_|i) h s a b
  · constructor
    · intro j l
      have k : j < e.size := by rw [e.length];exact l
      rw [widthAt,zero_mul,zero_add,stitch,ite_eq_left k,Batch.tape,r,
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

theorem finite_sequence (J : Issuer F) (x : Walk R z P z') (o : Ordered n z) (t : ℕ) :
    ∃ Q l k f, Chain J R z P t Q l k f ∧ Faithful J n z t Q k ∧ hopBack^[k] z = z' := by
  induction x generalizing t with
  | stop => exact ⟨fun _ => idleAt F 0 true,0,0,0,.done,fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | @step _ _ _ _ _ z _ _ w _ ih =>
    obtain ⟨s,a⟩ := reference_map w.state.root.data.length
    let e : Batch _ z _ := ⟨w,Held.Online.init 0 0 (fun _ _ => 0),s,heads n z,a,
      fun i => tab_in _ _ i.isLt,o⟩
    obtain ⟨Q,l,k,f,u,v,d⟩ := ih (o.hop w) (t+1)
    refine ⟨_,_,_,_,Chain.step e u,Faithful.step e rfl v,?_⟩
    rw [Function.iterate_succ_apply];exact d

end

/-! A finite history of the full movement, through the exit boundary. The reference choices of input panels and maps in the existence proof can be replaced by any issued reconstruction. -/
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
open Track (heads)

structure Full (J : Issuer F) (a : Track F) : Prop extends Exposed a where
  entry : Track.Entry a.wide a.start a.ranking
  commands : Faithful J a.wide a.start 0 a.tape a.stops
  mass : bulks a.tape (a.pos a.stops) ≤ 20*(a.top+1)
  complete : hopBack^[a.stops] a.start = conclude a.start

variable {a₃ : Track F}

namespace Full
variable (u₃ : Full J a₃)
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

end Full

end Timeline

end Uncut

end NR53.Phys
