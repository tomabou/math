import NR53.BookOrigin
import NR53.BookLayer

/-! Local assembly of directories. The proof-only set of reached visits is independent of the code and of the execution cost. Each installation supplies the actual page, and may use only previously justified visits. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
variable {z : Region} {ref : ℕ → Option z.H} {C : Return F → Prop}

structure Visit (F : Type) where
  arg : Argument F
  region : Region
  links : ℕ → Option region.H
  result : Return F → Prop

def directory (s : Set (Visit F)) : Directory F (↥s) where
  raw i := i.val.arg
  zone i := i.val.region
  ref i := i.val.links
  claim i := i.val.result

inductive Built : Visit F → Prop
  | install {r : Visit F} (s : Set (Visit F))
      (b : Budgeted (arrive r.arg) r.region r.links)
      (localProof : ∀ t : Set (Visit F), s ⊆ t → ∀ h : r ∈ t, Origin (directory t) ⟨r,h⟩)
      (prior : ∀ j ∈ s, Built j) : Built r

def registry (F : Type) [Field F] [DecidableEq F] : Set (Visit F) := {r | Built r}

def Serves (a : Argument F) (z : Region) (C : Return F → Prop) : Prop :=
  ∃ (f : ℕ → Option z.H) (c : Return F → Prop),
    Built (F:=F) ⟨a,z,f,c⟩ ∧ ∀ y, c y → C y

theorem built {r : Visit F} (b : Budgeted (arrive r.arg) r.region r.links)
    (k : ∀ t, registry F ⊆ t → ∀ h : r ∈ t, Origin (directory t) ⟨r,h⟩) : Built r :=
  .install (registry F) b k (fun _ e => e)

theorem in_budget (i : ↥(registry F)) :
    Budgeted ((directory (registry F)).arg i) ((directory (registry F)).zone i)
      ((directory (registry F)).ref i) := by
  obtain ⟨v,y⟩ := i
  cases (show Built v from y) with
  | install _ b _ _ => exact b

theorem in_origin (i : ↥(registry F)) : Origin (directory (registry F)) i := by
  obtain ⟨v,y⟩ := i
  cases (show Built v from y) with
  | install s _ p l => exact p _ l y

theorem Serves.found (h : Serves a z C) {t : Set (Visit F)} (i : registry F ⊆ t) :
    ∃ j, (directory t).raw j = a ∧ (directory t).zone j = z ∧
      ∀ y, (directory t).claim j y → C y := by
  obtain ⟨f,c,u,k⟩ := h
  exact ⟨⟨⟨a,z,f,c⟩,i u⟩,rfl,rfl,k⟩

theorem Serves.mono {B : Return F → Prop} (h : Serves a z C) (i : ∀ y, C y → B y) :
    Serves a z B := by
  obtain ⟨f,c,u,k⟩ := h
  exact ⟨f,c,u,fun y e => i _ (k y e)⟩

end

/-! A local proof can reuse exactly the previously installed children without referring to a particular universe of directories. -/
section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}
variable {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {u : U} {T : Finset U} {w : Directory F J} {z : Region} {ref : ℕ → Option z.H}

abbrev atlas (F : Type) [Field F] [DecidableEq F] := directory (registry F)
variable {L : Set (Visit F)} {f : Fin (size a) → F}

theorem Handles.raise (h : Handles (atlas F) a z ref R π σ Q u) (e : registry F ⊆ L) :
    Handles (directory L) a z ref R π σ Q u := by
  unfold Handles at *
  generalize ref (R.tip u).val = j at *
  cases j
  · exact h
  refine ⟨h.1,fun t q => ?_⟩
  obtain ⟨i,b,c,r⟩ := h.2 _ q
  exact ⟨⟨i.val,e i.property⟩,b,c,r⟩

theorem Selected.raise (h : Selected (atlas F) a z ref R S π σ Q f) (e : registry F ⊆ L) :
    Selected (directory L) a z ref R S π σ Q f :=
  ⟨h.odd,fun _ t q _ y => (h.nodes _ t q _ y).raise e⟩

def Claims (A : Tagged F (Fin (size a)) (Fin (count a))) (j : Fin (size a)) (v : Mem F)
    (y : Return F) :=
  Shot (A (Pool.chosen (count a) y.2.2)) j (atN (size a) v) y.1 (atN (size a) y.2.1)

theorem descent (p : Realizes π σ (forget (Q (R.tag u)))
      (stars F (R.hub (R.tag u)) (group R (R.tag u))))
    (h : ∀ v, Query π σ (R.hub (R.tag u)) (group R (R.tag u))
      (π (R.tip u)) (σ (R.tip u)) (atN (size a) v) →
      Serves (pass a (R.hub (R.tag u)).val v) z
        (Claims (a:=a) (Q (R.tag u)) (R.hub (R.tag u)) v)) :
    Descent (atlas F) a R π σ Q u z :=
  ⟨p,fun v q => (h v q).found Set.Subset.rfl⟩

end

/-! A child interface stated on physical axes only. It quantifies over scalar tests of either orientation, including those passed through a repeated pivot. -/
section
open Skew Skew.Hubs Wedge Wedge.Recover
variable {N p m : ℕ} {M : Set (Fin N)} {j i : Fin N}
  {A : Tagged F (Fin N) (Fin p)} {π σ : Fin N → ℤ}
  {x : Pointer} {Y : Option Region} {B : Book F} {z : Region}

def responseTo (A : Tagged F (Fin N) (Fin p)) (j : Fin N) (v : Mem F) (y : Return F) :=
  Shot (A (Pool.chosen p y.2.2)) j (atN N v) y.1 (atN N y.2.1)

def Access (A : Tagged F (Fin N) (Fin p)) (j : Fin N) (M : Set (Fin N))
    (π σ : Fin N → ℤ) (x : Pointer) (Y : Option Region) (m : ℕ) (B : Book F) :=
  match Y with
  | none => ∃ (r : Fin p) (i : Fin N),
    x = (false,r.val,i.val) ∧ (∀ k ∈ M, k ≠ j → k = i) ∧ Direct A r M
  | some z => ∀ (v : Mem F) c b, Query π σ j M c b (atN N v) →
    Serves (((m,p),x,B),v) z (responseTo A j v)

def available (A : Tagged F (Fin N) (Fin p)) (j : Fin N) (M : Set (Fin N))
    (π σ : Fin N → ℤ) (x : Pointer) (Y : Option Region) (m : ℕ) (B : Book F) (W : Set ℕ) :=
  ∀ C : Book F, Set.EqOn B C W → Access A j M π σ x Y m C

theorem available.keep {C : Book F} {W V : Set ℕ}
    (t : available A j M π σ x Y m B W) (eq : Set.EqOn B C W) (s : W ⊆ V) :
    available A j M π σ x Y m C V :=
  fun _ h => t _ (eq.trans (h.mono s))

theorem available.pair {W : Set ℕ} {r : Fin p} (t : ∀ k ∈ M, k ≠ j → k = i)
    (v : Direct A r M) : available A j M π σ (false,r.val,i.val) none m B W :=
  fun _ _ => ⟨r,i,rfl,t,v⟩

theorem available.adapt {W : Set ℕ} {Q : Tagged F (Fin N) (Fin p)} {ρ : Fin N → ℤ}
    (t : available A j M π σ x (some z) m B W)
    (r : Realizes π σ (forget A) (stars F j M)) (e : Extends j A Q π ρ M M) :
    available Q j M ρ σ x (some z) m B W := by
  intro C h v w b q
  obtain ⟨u,p⟩ := e.query q q.nonzero
    (fun i s => by_contra fun y => s (q.supported i y).1) (fun _ _ => rfl)
  exact (t C h v u b p).mono (fun _ a => e.shot r p (fun _ _ => rfl) a)

end

end Book

end NR53.Recovery
