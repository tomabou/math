import Rank2.Forest.Donor
import Rank2.Forest.Vault

/-! A complementary frame is retained by a label map and two read-only
banks. Empty components need only the zero row type. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Code Run Internal
open Rank2.Forest.Frame
open scoped Classical

abbrev Slots {m : ℕ} (B : Support m) {I : Type} (e : I → Line m) :=
  InsideRows (Space.block B) e

structure Stand (A : Wire) {m : ℕ} (B : Support m) {I : Type} (e : I → Line m) where
  labels : Frame.Labels (Slots B e) (Line m)
  view : Program.Input A (Slots B e) (Line m)

variable {A A' : Wire} {m p w h : ℕ} {Y : Memory m p} {B : Support m}
    {I K : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {e : I → Line m} {s : Stand A B e} {g : Gauge K} {x : A K}
    {U : Matrix I (Line m) K}

namespace Stand

def Ready (s : Stand A B e) (g : Gauge K) (x : A K) (U : Matrix I (Line m) K) (h : ℕ) :=
  ∃ G : Frame.Data (Slots B e) (Line m) K, G.labels = s.labels ∧
    Frame.Valid (supplement (Space.block B) e U) G ∧ Frame.Full G ∧
    Program.Ready g s.view x G 4 h

def pull (s : Stand A B e) (p : Code A' A) : Stand A' B e :=
  ⟨s.labels,s.view.pull p⟩

theorem Ready.pull (hs : s.Ready g x U h) {p : Code A' A} {y : A' K}
    (hp : Meets (p.run (height g) y) x 0 0) :
    (s.pull p).Ready g y U h := by
  obtain ⟨G,he,hv,hf,hr⟩ := hs
  exact ⟨G,he,hv,hf,
    (hr.left.pull hp).weaken (by decide) (max_eq_right (Nat.zero_le _)).le,
    (hr.rows.pull hp).weaken (by decide) (max_eq_right (Nat.zero_le _)).le⟩

theorem Ready.hits (hs : s.Ready g x U h) :
    Space.Hits (supplement (Space.block B) e U) (Frame.pos s.labels) := by
  obtain ⟨G,he,hv,hf,_⟩ := hs
  rw [←he]
  exact Frame.Full.hits hv hf

def empty (A : Wire) {m : ℕ} (B : Support m) {I : Type} (e : I → Line m) : Stand A B e :=
  ⟨Sum.inr,⟨fun _ _ => .lit false,fun _ _ => .lit false⟩⟩

theorem empty_ready (hb : ∀ _ : Slots B e, False) :
    (empty A B e).Ready g x U h := by
  let M := supplement (Space.block B) e U
  exact ⟨Frame.units M,rfl,Frame.valid_units M,fun i => (hb i).elim,
    fun i => (hb i).elim,fun i => (hb i).elim⟩

theorem empty_columns :
    Frame.columns (empty A B e).labels = ∅ := by
  ext j
  simp [Frame.column_iff,empty]

end Stand

abbrev Stands (A : Wire) (Y : Memory m p) (e : I → Line m) :=
  ∀ i, Stand A (Y.forest.set i) e

def Staged (g : Gauge K) (r : Stands A Y e) (x : A K) (U : Matrix I (Line m) K)
    (h : ℕ) := ∀ i, (r i).Ready g x U h

variable {r : Stands A Y e}

def Stands.readAt (r : Stands A Y e) :
    ∀ i : Option Y.nodes, Stand A (Y.portion i) e
  | none => Stand.empty A _ _
  | some i => r i

theorem Staged.readyAt (hr : Staged g r x U h) (i : Option Y.nodes) :
    (Stands.readAt r i).Ready g x U h := by
  cases i with
  | none => exact Stand.empty_ready (fun i => nomatch i.property)
  | some i => exact hr i

def Stands.pull (r : Stands A Y e) (p : Code A' A) : Stands A' Y e :=
  fun i => (r i).pull p

theorem Staged.pull (hr : Staged g r x U h) {p : Code A' A} {y : A' K}
    (hp : Meets (p.run (height g) y) x 0 0) : Staged g (Stands.pull r p) y U h :=
  fun i => (hr i).pull hp

end Rank2.Forest.Space
