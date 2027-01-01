import FastLDMI.Audit.Outside.Follow

/-!
# A single request at the outlet

The success flag is an output. It is not an instruction choosing where to
stop a line. All sources reachable from `Direct` are built from `input`
and `through`. The return stack stores the notes from precisely the calls
which produced the actual messages.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


inductive Drive (M : Station.Inbox I K) :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → (c : Stream α.Wire) →
    c.State → r.State → c.Trace → Bool → Result (c.Trace × r.Reports) → Prop
  | cold {c : Stream Unit} {s a f k} :
      c.Step s none f k →
      Drive M .finish c s () a false ⟨(f a,()),k+offload⟩
  | hot {c : Stream Unit} {s a t f k} :
      c.Step s (some ((),t)) f k →
      Drive M .finish c s () a true ⟨(f a,()),k+offload⟩
  | layer {P Q : Type} {α : Cable I P} {β : Cable I Q}
      {u : Chip I K α β} {l : Receipt I K D β.Wire} {r : Rig I K D β}
      {c : Stream α.Wire} {s t x a b z} :
      Drive M r (through u M c) (s,t) x (a,[]) b z →
      Drive M (.layer u l r) c s (t,x) a b
        ⟨(z.value.1.1,(z.value.1.2,z.value.2)),prepareStage+z.cost⟩

variable {c : Stream α.Wire} {s : c.State} {f : c.Trace → c.Trace}
    {r : Rig I K D α} {x : r.State} {v w : Bool} {z : Result r.Reports}
    {xs : List α.Wire} {j : ℕ}

theorem outlet (q : Run M r x xs w z) (h : Read c s xs w f j) (a : c.Trace) :
    Drive M r c s x a w ⟨(f a,z.value),j+z.cost⟩ := by
  induction q generalizing j with
  | cold =>
    cases h with
    | cold e => exact .cold e
  | hot =>
    cases h with
    | cons e b =>
      cases b
      exact .hot e
  | @layer P Q α β u l r s₀ x xs ys w y v b d ih =>
    obtain ⟨g,m,e⟩ := follow b h
    have t := ih m (a,[])
    rw [e] at t
    have v₀ := Drive.layer (l:=l) t
    dsimp only at v₀ ⊢
    rw [show prepareStage+(j+y.cost+v.cost) = j+(prepareStage+y.cost+v.cost) by omega] at v₀
    exact v₀

theorem unique {a : c.Trace} {z y : Result (c.Trace × r.Reports)}
    (i : Fixed c) (h : Drive M r c s x a v z) (j : Drive M r c s x a w y) :
    v = w ∧ z = y := by
  induction h generalizing w with
  | cold t =>
    cases j with
    | cold e =>
      obtain ⟨_,rfl,rfl⟩ := i t e
      exact ⟨rfl,rfl⟩
    | hot e => cases (i t e).1
  | hot t =>
    cases j with
    | cold e => cases (i t e).1
    | hot e =>
      obtain ⟨_,rfl,rfl⟩ := i t e
      exact ⟨rfl,rfl⟩
  | layer d ih =>
    cases j with
    | layer e =>
      obtain ⟨rfl,rfl⟩ := ih (fixed i) e
      exact ⟨rfl,rfl⟩

def Direct (M : Station.Inbox I K) (r : Rig I K D α) (x : r.State)
    (xs : List α.Wire) (w : Bool) (z : Result r.Reports) :=
  Drive M r (input α.Wire) xs x () w ⟨((),z.value),z.cost⟩

theorem Direct.unique {y : Result r.Reports}
    (h : Direct M r x xs v z) (e : Direct M r x xs w y) : v = w ∧ z = y := by
  obtain ⟨i,j⟩ := Pull.unique (fixed_input _) h e
  simp only [MM.Result.mk.injEq,Prod.mk.injEq] at j
  exact ⟨i,congrArg₂ MM.Result.mk j.1.2 j.2⟩

theorem direct (h : Run M r x xs w z) : Direct M r x xs w z := by
  have t := outlet h (read_input xs w) ()
  rw [Nat.zero_add] at t
  exact t

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
