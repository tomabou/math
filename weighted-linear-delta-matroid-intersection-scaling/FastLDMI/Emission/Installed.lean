import FastLDMI.Emission.Project
import FastLDMI.Emission.Arrays
import FastLDMI.DTree.Service
import FastLDMI.DTree.Admission.Certified

/-! Both pickers can use the stored inverse column without constructing an inverse on demand. The maximum picker also uses it for the very first site. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]
variable [Field K] [DecidableEq K]
variable [Fintype T] [Fintype I]

set_option synthInstance.maxSize 1000

def pick (q : DTree.Processor K) : Tier.Service.Picker T I K :=
  fun a _ r want U f X j => do
    let A ← Route.load r X
    Pulse.invoke (project q a r want U f.tree X j.events A j.axis.symm)

theorem pick_eq (q : DTree.Processor K) :
    pick (T:=T) (I:=I) q = Root.pick T I q := by
  funext a b r want U f X j
  simp only [pick,Root.pick,project_eq]

def picker (G : MM.Kernels) (a : Axis T) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (U : Finset T) (u : Store (Axes T I) K) (x : Traverse.State (Axes T I) K)
    (c : Column T I r.len) (J : Tier.Stream.Jobs (Axes T I) K k) := do
  let B ← Route.load r x
  let y ← Pulse.invoke (Maximum.solve G a r U u)
  let t ← Pulse.fst y
  let w ← Pulse.snd y
  let sel ← Pulse.fst w
  let b ← Pulse.ref c
  let F ← Pulse.ref J
  let h ← Pulse.read b ⟨0,pos⟩
  let out ← Pulse.invoke (exchange G a (Index.ofAxis r) h u t sel b x B F)
  Pulse.join t out

theorem pulse_ext {A : Type} {p q : Pulse A} (v : p.val = q.val)
    (c : p.time = q.time) : p = q := by
  cases p
  cases q
  cases v
  cases c
  rfl

theorem picker_eq (G : MM.Kernels) (a : Axis T) (r : Axis (Axes T I))
    (pos : 0 < r.len) (U : Finset T) (u : Store (Axes T I) K)
    (x : Traverse.State (Axes T I) K) (j : Tier.Stream.Report (Axes T I) K r.len) :
    picker G a r pos U u x j.axis.symm j.events = Maximum.picker G a r pos U u x j := by
  apply pulse_ext <;>
    simp only [picker,Maximum.picker,Pulse.bind_val,Pulse.bind_time,
      Pulse.ref_val,Pulse.ref_time,exchange_eq]

end
end FastLDMI.Emission

/-! Apply the two clients to the handles produced by the report preparation prefix. No column inversion, list length computation, or new tabulation occurs at these entry points. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]
variable [Field K] [DecidableEq K]
variable [Fintype T] [Fintype I]

set_option synthInstance.maxSize 1000


def fromReport (j : Tier.Stream.Report V K m) : Sources V K m j.tape.length :=
  ⟨⟨_,rfl,j.events⟩,⟨fun i => (j.axis i).val,j.axis.symm⟩⟩

omit [DecidableEq K] in
theorem handles [DecidableEq V] (r : Axis V) (d : MM.Bank) (H : ℕ)
    (R : Matrix V V K) (es : List (Traverse.Entry V K)) :
    (prepare r es).value = fromReport (Tier.Stream.buildReport r d H R es).val :=
  congrArg MM.Result.value (prepare_eq r es)

def directProject (q : DTree.Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (u : Store (Axes T I) K)
    (x : Traverse.State (Axes T I) K) (s : Sources (Axes T I) K r.len k)
    (B : Matrix (Axes T I) (Axes T I) K) :=
  project q a r want U u x s.jobs.view B s.indices.reverse

theorem installed_project (q : DTree.Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (u : Store (Axes T I) K)
    (x : Traverse.State (Axes T I) K) (B : Matrix (Axes T I) (Axes T I) K)
    (d : MM.Bank) (H : ℕ) (R : Matrix (Axes T I) (Axes T I) K)
    (es : List (Traverse.Entry (Axes T I) K)) :
    directProject q a r want U u x (prepare r es).value B =
      Root.project q a r want U u x (Tier.Stream.buildReport r d H R es).val B := by
  refine (congrArg (fun z => directProject q a r want U u x z B)
    (handles r d H R es)).trans ?_
  exact project_eq q a r want U u x (Tier.Stream.buildReport r d H R es).val B

def directPick (q : DTree.Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (f : Tier.Install.Snapshot T I K)
    (x : Traverse.State (Axes T I) K) (s : Sources (Axes T I) K r.len k) := do
  let B ← Route.load r x
  Pulse.invoke (directProject q a r want U f.tree x s B)

theorem installed_pick (q : DTree.Processor K) (a : Axis T) (b : Axis I)
    (r : Axis (Axes T I)) (want : Bool) (U : Finset T) (f : Tier.Install.Snapshot T I K)
    (x : Traverse.State (Axes T I) K) (d : MM.Bank) (H : ℕ)
    (R : Matrix (Axes T I) (Axes T I) K) (es : List (Traverse.Entry (Axes T I) K)) :
    directPick q a r want U f x (prepare r es).value =
      Root.pick T I q a b r want U f x (Tier.Stream.buildReport r d H R es).val := by
  have h (B) := installed_project q a r want U f.tree x B d H R es
  simp only [directPick,Root.pick,h]

def directMaximum (G : MM.Kernels) (a : Axis T) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (U : Finset T) (u : Store (Axes T I) K) (x : Traverse.State (Axes T I) K)
    (s : Sources (Axes T I) K r.len k) :=
  picker G a r pos U u x s.indices.reverse s.jobs.view

theorem installed_maximum (G : MM.Kernels) (a : Axis T) (r : Axis (Axes T I))
    (pos : 0 < r.len) (U : Finset T) (u : Store (Axes T I) K)
    (x : Traverse.State (Axes T I) K) (d : MM.Bank) (H : ℕ)
    (R : Matrix (Axes T I) (Axes T I) K) (es : List (Traverse.Entry (Axes T I) K)) :
    directMaximum G a r pos U u x (prepare r es).value =
      Maximum.picker G a r pos U u x (Tier.Stream.buildReport r d H R es).val := by
  refine (congrArg (fun z => directMaximum G a r pos U u x z)
    (handles r d H R es)).trans ?_
  exact picker_eq G a r pos U u x (Tier.Stream.buildReport r d H R es).val

end
end FastLDMI.Emission

/-! Specialize the data-only entry points to the two static processor choices made by the solver. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]
variable [Field K] [DecidableEq K]
variable [Fintype T] [Fintype I]

set_option synthInstance.maxSize 1000

def regular (a : Axis T) (r : Axis (Axes T I)) (G : MM.Kernels)
    (want : Bool) (U : Finset T) (f : Tier.Install.Snapshot T I K)
    (x : Traverse.State (Axes T I) K) (s : Sources (Axes T I) K r.len k) :=
  directPick (DTree.sparse K G) a r want U f x s

theorem regular_eq (a : Axis T) (b : Axis I) (r : Axis (Axes T I))
    (p : 0 < r.len) (G : MM.Kernels) (M : ℕ)
    (want : Bool) (U : Finset T) (f : Tier.Install.Snapshot T I K)
    (x : Traverse.State (Axes T I) K) (d : MM.Bank) (H : ℕ)
    (R : Matrix (Axes T I) (Axes T I) K) (es : List (Traverse.Entry (Axes T I) K)) :
    regular a r G want U f x (prepare r es).value =
      (DTree.Admission.panel K a b r p G M).pick a b r want U f x
        (Tier.Stream.buildReport r d H R es).val :=
  installed_pick (DTree.sparse K G) a b r want U f x d H R es

def balanced (a : Axis T) (r : Axis (Axes T I)) (G : MM.Kernels)
    (want : Bool) (U : Finset T) (f : Tier.Install.Snapshot T I K)
    (x : Traverse.State (Axes T I) K) (s : Sources (Axes T I) K r.len k) :=
  directPick (DTree.Rapid.dense K G) a r want U f x s

theorem balanced_eq (cfg : Tier.Panel.Solver T I K) (want : Bool) (U : Finset T)
    (f : Tier.Install.Snapshot T I K) (x : Traverse.State (Axes T I) K)
    (d : MM.Bank) (H : ℕ) (R : Matrix (Axes T I) (Axes T I) K)
    (es : List (Traverse.Entry (Axes T I) K)) :
    balanced cfg.left cfg.both cfg.fast want U f x (prepare cfg.both es).value =
      (DTree.Admission.clean cfg).pick cfg.left cfg.right cfg.both want U f x
        (Tier.Stream.buildReport cfg.both d H R es).val :=
  installed_pick (DTree.Rapid.dense K cfg.fast) cfg.left cfg.right cfg.both
    want U f x d H R es

end
end FastLDMI.Emission

/-! The first address used by the branch is the same ordinal at which
the paid copy wrote the entry. The second address is exactly that entry. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
noncomputable section

variable {V K T I : Type}

theorem dense_cell [DecidableEq V] (r : Axis V) (l : List V) (h : l.length = r.len)
    (i : Fin r.len) :
    (Pulse.Consecutive.write l 0 (fun _ => none)).value.cell i.val =
      some ((dense r l h).value.reverse i) := by
  simp only [dense_eq,columns_vector]
  exact (Pulse.Consecutive.exact l (fun _ => none)).2.2 (Fin.cast h.symm i)

theorem prepared_cell [DecidableEq V] (r : Axis V) (es : List (Traverse.Entry V K))
    (i : Fin r.len) :
    let l := (OrderTape.order r (Tier.Stream.copy es).val).val
    (Pulse.Consecutive.write l 0 (fun _ => none)).value.cell i.val =
      some ((prepare r es).value.indices.reverse i) :=
  dense_cell r _ (OrderTape.bound r (Tier.Stream.copy es).val le_rfl).1.length_eq i

theorem lookup_address [DecidableEq T] [DecidableEq I] (r : Axis (Axes T I))
    (es : List (Traverse.Entry (Axes T I) K)) (D : Finset (Axes T I)) (i : Fin r.len) :
    let c := (prepare r es).value.indices.reverse
    let y := lookup c D i
    let l := (OrderTape.order r (Tier.Stream.copy es).val).val
    (Pulse.Consecutive.write l 0 (fun _ => none)).value.cell i.val = some y.value.1 ∧
    y.value.2 = decide (y.value.1 ∈ D) ∧ y.events.length = 8 :=
  ⟨prepared_cell r es i,rfl,rfl⟩

end
end FastLDMI.Emission
