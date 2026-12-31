import Rank2.Forest.Pick

/-!
# Program fragments with a statically labelled continuation
A fragment transforms its input into a label and live registers. The
label controls the program to run next. A theorem about a fragment
certifies the cost on the branch reached, including all tests up to
that branch. This permits charges that depend on the observed outcome.
Only `Code` can form programs in a fragment.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A B D : Wire} {I : Type*} {J : Type*} {K : Type} {V : I → Wire} {W : J → Wire}

def Flow (A : Wire) (V : I → Wire) :=
  ∀ (D B : Wire), Code D B → (∀ i, Code (Both D (V i)) B) → Code (Both D A) B

namespace Flow

def fail : Flow A V := fun _ _ no _ => .seq .fst no

def send (i : I) (p : Code A (V i)) : Flow A V :=
  fun _ _ _ k => .seq (.pair .fst (.seq .snd p)) (k i)

def branch (p : Code A Flag) (f g : Flow A V) : Flow A V :=
  fun D B no k => .cond (.seq .snd p) (f D B no k) (g D B no k)

def bind (f : Flow A V) (g : ∀ i, Flow (V i) W) : Flow A W :=
  fun D B no k => f D B no (fun i => g i D B no k)

def after (p : Code A D) (f : Flow D V) : Flow A V :=
  fun U B no k => .seq (.pair .fst (.seq .snd p)) (f U B no k)

def keep (p : Code A D) (f : Flow (Both A D) V) : Flow A V :=
  after (.pair .arg p) f

def label (i : I) : Flow A (fun _ : I => A) := send i .arg

def fixed (p : Code A D) : Flow A (fun _ : Unit => D) := send () p

def choose {I : Type} (t : I → Code A Flag) (l : List I) : Flow A (fun _ : I => A) :=
  fun _ _ no k => Branch.pick (fun i => .seq .snd (t i)) l k (.seq .fst no)

def first {I : Type} (t : I → Code A Flag) (l : List I) : Flow A (fun _ : Option I => A) :=
  fun _ _ _ k => Branch.first (fun i => .seq .snd (t i)) k l

end Flow

variable [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {f : Flow A V} {x : A K}
    {h w t u v b : ℕ} {P Q : ∀ i, V i K → ℕ → Prop}
    {R : ∀ j, W j K → ℕ → Prop} {S : B K → Prop}

structure Before {α : Type} (r s : Run α) (w h : ℕ) : Prop where
  val : r.val = s.val
  work : r.work ≤ w + s.work
  peak : r.peak ≤ max h s.peak

theorem Before.trans {α : Type} {r s t : Run α}
    (hr : Before r s w h) (hs : Before s t v b) :
    Before r t (w+v) (max h b) :=
  ⟨hr.val.trans hs.val,hr.work.trans ((Nat.add_le_add_left hs.work _).trans_eq
    (Nat.add_assoc _ _ _).symm),hr.peak.trans ((max_le_max le_rfl hs.peak).trans_eq
      (max_assoc _ _ _).symm)⟩

theorem Before.exact {D : Wire} {p : Code A D} {y : D K} (k : Code D B)
    (hp : Meets (p.run (height g) a) y w h) :
    Before ((p.seq k).run (height g) a) (k.run (height g) y) w h := by
  simpa only [run,bind_val,bind_work,bind_peak,hp.1] using
    (show Before ((p.run (height g) a).bind (k.run (height g)))
      (k.run (height g) y) w h from by
      exact ⟨by simp only [bind_val,hp.1],by simp only [bind_work,hp.1]; gcongr; exact hp.2.1,
        by simp only [bind_peak,hp.1]; gcongr; exact hp.2.2⟩)

theorem Before.finish {α : Type} {r s : Run α} {y : α}
    (hr : Before r s w h) (hs : Meets s y v b) : Meets r y (w+v) (max h b) :=
  ⟨hr.val.trans hs.1,hr.work.trans (Nat.add_le_add_left hs.2.1 _),
    hr.peak.trans (max_le_max le_rfl hs.2.2)⟩

def Flows (g : Gauge K) (f : Flow A V) (a : A K) (P : ∀ i, V i K → ℕ → Prop) (h : ℕ) :=
  ∀ (D B : Wire) (no : Code D B) (k : ∀ i, Code (Both D (V i)) B) (x : D K),
    ∃ i y w, P i y w ∧ Before ((f D B no k).run (height g) (x,a)) ((k i).run (height g) (x,y)) w h

namespace Flows

theorem change (hf : Flows g f a P h)
    (hp : ∀ i y w, P i y w → Q i y w) : Flows g f a Q h := by
  intro D B no k x
  obtain ⟨i,y,w,hi,he⟩ := hf D B no k x
  exact ⟨i,y,w,hp i y w hi,he⟩

theorem weaken (hf : Flows g f a P h) (hh : h ≤ b) : Flows g f a P b := by
  intro D B no k x
  obtain ⟨i,y,w,hi,he⟩ := hf D B no k x
  exact ⟨i,y,w,hi,he.val,he.work,he.peak.trans (max_le_max hh le_rfl)⟩

theorem budget (hf : Flows g f a P h)
    (hp : ∀ i y w, P i y w → ∃ v, w ≤ v ∧ Q i y v) : Flows g f a Q h := by
  intro D B no k x
  obtain ⟨i,y,w,hi,he⟩ := hf D B no k x
  obtain ⟨v,hv,hq⟩ := hp i y w hi
  exact ⟨i,y,v,hq,he.val,he.work.trans (Nat.add_le_add_right hv _),he.peak⟩

theorem send {i : I} {p : Code A (V i)} {y : V i K}
    (he : Meets (p.run (height g) a) y w h) (hp : P i y w) :
    Flows g (Flow.send i p) a P h :=
  fun D _ _ k x => ⟨i,y,w,hp,Before.exact (k i) (by
    have hs : Meets (Code.snd.run (height g) (x,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    have ht : Meets (Code.fst.run (height g) (x,a)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (pair_meets ht (seq_meets hs he)).weaken (by omega) (by omega))⟩

theorem label {P : I → A K → ℕ → Prop} {i : I} (hp : P i a 0) :
    Flows g (Flow.label i) a P h :=
  send (V := fun _ => A) ⟨rfl,le_rfl,Nat.zero_le _⟩ hp

theorem bind {l : ∀ i, Flow (V i) W}
    (hf : Flows g f a P h)
    (hl : ∀ i y w, P i y w → Flows g (l i) y (fun j z t => R j z (w+t)) b) :
    Flows g (f.bind l) a R (max h b) := by
  intro D B no k x
  obtain ⟨i,y,w,hi,he⟩ := hf D B no (fun i => l i D B no k) x
  obtain ⟨j,z,t,hj,hs⟩ := hl i y w hi D B no k x
  exact ⟨j,z,w+t,hj,he.trans hs⟩

theorem bind_same {l : ∀ i, Flow (V i) W}
    (hf : Flows g f a P h)
    (hl : ∀ i y w, P i y w → Flows g (l i) y (fun j z t => R j z (w+t)) h) :
    Flows g (f.bind l) a R h := (hf.bind hl).weaken (max_le le_rfl le_rfl)

theorem finish {no : Code D B} {k : ∀ i, Code (Both D (V i)) B} {x : D K}
    (hf : Flows g f a P h)
    (hk : ∀ i y w, P i y w → ∃ u, w + u ≤ v ∧ Runs g (k i) (x,y) S u b) :
    Runs g (f D B no k) (x,a) S v (max h b) := by
  obtain ⟨i,y,w,hi,he⟩ := hf D B no k x
  obtain ⟨u,hu,z,hz,hs⟩ := hk i y w hi
  exact ⟨z,(he.finish hz).weaken hu le_rfl,hs⟩

end Flows
end Rank2.Forest
