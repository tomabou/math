import FastLDMI.Pulse.Core
import FastLDMI.Execution.Steps.Events

/-! Replacing selected view accesses inside the existing charged loops. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

/-- Link local scalar traces to already metered subroutines. The only
new primitive leaf computations below come from explicit event lists. -/
structure Count (A : Type) where
  private mk ::
  value : A
  cost : ℕ

def charge (p : Pulse A) : Count A := ⟨p.val,p.time⟩
def events (p : Evaluation A) : Count A := ⟨p.value,p.events.length⟩

def bind (p : Count A) (f : A → Count B) : Count B :=
  let q := f p.value
  ⟨q.value,p.cost+1+q.cost⟩

instance : Bind Count := ⟨bind⟩

theorem bind_charge (p : Pulse A) (f : A → Pulse B) :
    (charge p >>= fun i => charge (f i)) = charge (p >>= f) := rfl

theorem charge_ref (x : A) : (charge (Pulse.ref x)).value = x := rfl

/-- Read a finite array of results with the same loop as `Pulse.tab`. -/
def tab (d : Axis V) (p : V → Count A) : Count (V → A) :=
  ⟨fun i => (p i).value,4 + Scan.Machine.Code.visits (fun i => (p i).cost) d.indices⟩

theorem tab_charge (d : Axis V) (p : V → Pulse A) :
    tab d (fun i => charge (p i)) = charge (Pulse.tab d p) := rfl

def roll (l : List V) (p : V → Count A) (x : B) (g : A → B → Count B) : Count B :=
  match l with
  | [] => ⟨x,1+1+1⟩
  | i::is =>
    let u := p i
    let b := roll is p x g
    let y := g u.value b.value
    ⟨y.value,1+1+1+1+u.cost+1+b.cost+1+y.cost⟩

theorem roll_charge (l : List V) (p : V → Pulse A) (x : B) (g : A → B → Pulse B) :
    roll l (fun i => charge (p i)) x (fun a b => charge (g a b)) =
      charge (Pulse.roll l p x g) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [roll,Pulse.roll,ih]; rfl

/-- Observation by a representation map. Only used in specifications. -/
def denotes (f : A → B) (x : Count A) : Count B := ⟨f x.value,x.cost⟩

theorem denotes_bind {X Y : Type} {p : Count X} {q : Pulse Y}
    {f : A → B} {g : X → Y} {u : X → Count A} {v : Y → Pulse B}
    (h : denotes g p = charge q) (k : ∀ x, denotes f (u x) = charge (v (g x))) :
    denotes f (p >>= u) = charge (q >>= v) := by
  have v₀ := (Count.mk.inj h).1
  have t₀ := (Count.mk.inj h).2
  have eq₁ := (Count.mk.inj (k p.value)).1
  have eq₂ := (Count.mk.inj (k p.value)).2
  change Count.mk (f (u p.value).value) (p.cost+1+(u p.value).cost) =
    Count.mk (v q.val).val (q.time+1+(v q.val).time)
  change g p.value = q.val at v₀
  change p.cost = q.time at t₀
  change f (u p.value).value = (v (g p.value)).val at eq₁
  change (u p.value).cost = (v (g p.value)).time at eq₂
  rw [eq₁,eq₂,v₀,t₀]

theorem denotes_iff (f : A → B) (p : Count A) (q : Pulse B) :
    denotes f p = charge q ↔ f p.value = q.val ∧ p.cost = q.time := Count.mk.injEq _ _ _ _ |>.to_iff

theorem denotes_then {X : Type} {f : A → B} (p : Pulse X) {u : X → Count A}
    {v : X → Pulse B} (k : ∀ x, denotes f (u x) = charge (v x)) :
    denotes f (charge p >>= u) = charge (p >>= v) :=
  denotes_bind (g := id) rfl k

theorem denotes_roll {X : Type} {f : A → B} (l : List X) {p : X → Count A}
    {q : X → Pulse B} (x : V) (g : B → V → Pulse V)
    (h : ∀ i, denotes f (p i) = charge (q i)) :
    roll l p x (fun a b => charge (g (f a) b)) = charge (Pulse.roll l q x g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨e,t⟩ := (denotes_iff ..).mp (h i)
    rw [roll,Pulse.roll,ih]
    dsimp only [charge]
    rw [e,t]

theorem denotes_tab {f : A → B} {p : V → Count A} {q : V → Pulse B}
    (d : Axis V) (h : ∀ i, denotes f (p i) = charge (q i)) :
    denotes (fun t i => f (t i)) (tab d p) = charge (Pulse.tab d q) := by
  have a := funext fun i => (Count.mk.inj (h i)).1
  have b := funext fun i => (Count.mk.inj (h i)).2
  unfold denotes tab charge
  simp only [a,b,Pulse.tab]

end
end FastLDMI.PressAudit
