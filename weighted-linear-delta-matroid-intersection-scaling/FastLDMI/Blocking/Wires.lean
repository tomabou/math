import FastLDMI.Blocking.Notes

/-!
A wire between rows carries the column edge witnessing its nonzero
minor. For each independent column edge, keep the wire between the
two pivot rows. At each incident column keep a reference to one such
wire, shared by all entries of that column.
-/

namespace FastLDMI.Blocking.Forest
open Sparse Root

abbrev Wire (X I W : Type) := Branch I (Branch X W)
abbrev Panel (X I W : Type) := List (Wire X I W) × (X → Option (Wire X I W))

variable {X I W K : Type} [Field K]
  {B : I → X → K} {A : I → Prop} {L : List (Branch X W)} {S : List (Note X I W)}
  {H : List (Wire X I W)} {w : Wire X I W} {x y : X} {i j : I}

def Pointed (B : I → X → K) (L : List (Branch X W)) (w : Wire X I W) :=
  w.2 ∈ L ∧ minor B w.1.1 w.1.2 w.2.1.1 w.2.1.2 ≠ 0

def Sound (B : I → X → K) (L : List (Branch X W)) (H : List (Wire X I W)) :=
  ∀ w ∈ H, Pointed B L w

theorem Sound.projects (h : Sound B L H) (r : arcs H i j) : plies B (arcs L) i j := by
  obtain ⟨⟨⟨i',j'⟩,e⟩,hw,w⟩ := r
  obtain ⟨he,nz⟩ := h _ hw
  simp only [Prod.mk.injEq] at w
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,⟨e,he,.inl rfl⟩,nz⟩
  exact ⟨_,_,⟨e,he,.inl rfl⟩,cross_swap nz⟩

theorem Sound.append {G : List (Wire X I W)} (a : Sound B L H) (b : Sound B L G) :
    Sound B L (H ++ G) :=
  fun w h => (List.mem_append.mp h).elim (a w) (b w)

theorem Sound.sub {G : List (Wire X I W)} (a : Sound B L H) (k : G ⊆ H) : Sound B L G :=
  fun _ h => a _ (k h)

def Touch (w : Wire X I W) (x : X) := x = w.2.1.1 ∨ x = w.2.1.2

def CoreWire (S : List (Note X I W)) (w : Wire X I W) :=
  ∃ e ∈ S, e.2.2 = some (w.1.1,some w.1.2) ∧ w.2 = original e

theorem Labelled.core (q : Labelled A B L S) (k : CoreWire S w) :
    A w.1.1 ∧ A w.1.2 ∧ Pointed B L w := by
  obtain ⟨e,he,eq,orig⟩ := k
  have a := q.basis e he
  rw [eq] at a
  cases a with
  | two hi hj d =>
    refine ⟨hi,hj,?_,?_⟩
    · rw [orig,← q.projects]; exact List.mem_map.mpr ⟨e,he,rfl⟩
    · rw [orig]; exact d

def core? (e : Note X I W) : Option (Wire X I W) :=
  match e.2.2 with
  | some (i,some j) => some ((i,j),original e)
  | _ => none

theorem core_cons {e : Note X I W} :
    CoreWire (e::S) w ↔ core? e = some w ∨ CoreWire S w := by
  simp only [CoreWire,List.mem_cons,or_and_right,exists_or,exists_eq_left]
  refine or_congr ?_ Iff.rfl
  rcases w with ⟨⟨i,j⟩,u⟩
  unfold core?
  cases e.2.2 with
  | none => simp
  | some p =>
    rcases p with ⟨a,_|b⟩
    · simp
    · simp [eq_comm]

structure Complete (S : List (Note X I W)) (z : Panel X I W) : Prop where
  listed : ∀ w, w ∈ z.1 ↔ CoreWire S w
  valid : ∀ x w, z.2 x = some w → Touch w x ∧ CoreWire S w
  hit : ∀ w, CoreWire S w → ∀ x, Touch w x → ∃ u, z.2 x = some u
  length : z.1.length ≤ S.length

variable [DecidableEq X]

def register (e : Note X I W) (z : Panel X I W) : Panel X I W :=
  match core? e with
  | none => z
  | some w => (w::z.1,Function.update (Function.update z.2 w.2.1.1 (some w)) w.2.1.2 (some w))

def panel (S : List (Note X I W)) : Panel X I W :=
  S.foldr register ([],fun _ => none)

theorem panel_complete (S : List (Note X I W)) : Complete S (panel S) := by
  induction S with
  | nil =>
    constructor <;> simp [CoreWire,panel]
  | cons e S ih =>
    change Complete (e::S) (register e (panel S))
    unfold register
    cases u : core? e with
    | none =>
      constructor
      · simp [ih.listed,core_cons,u]
      · intro x w hw
        obtain ⟨t,p⟩ := ih.valid _ _ hw
        exact ⟨t,core_cons.mpr (.inr p)⟩
      · intro w hw
        rw [core_cons,u] at hw
        exact ih.hit w (hw.resolve_left (by simp))
      exact ih.length.trans (by simp)
    | some w =>
      constructor
      · simp [ih.listed,core_cons,u,eq_comm]
      · intro x v hv
        simp only [Function.update_apply] at hv
        by_cases a : x = w.2.1.2
        · simp [a] at hv
          subst v; exact ⟨.inr a,core_cons.mpr (.inl u)⟩
        by_cases b : x = w.2.1.1
        · simp [b] at hv
          subst v; exact ⟨.inl b,core_cons.mpr (.inl u)⟩
        rw [if_neg a,if_neg b] at hv
        exact ⟨(ih.valid _ _ hv).1,core_cons.mpr (.inr (ih.valid _ _ hv).2)⟩
      · intro v hv x hx
        simp only []
        by_cases a : x = w.2.1.2
        · exact ⟨w,by subst x; simp⟩
        by_cases b : x = w.2.1.1
        · exact ⟨w,by rw [Function.update_of_ne a,b,Function.update_self]⟩
        rw [Function.update_of_ne a,Function.update_of_ne b]
        rcases core_cons.mp hv with p|p
        · have : w = v := Option.some.inj (u.symm.trans p)
          subst v; exact (hx.elim b a).elim
        exact ih.hit _ p _ hx
      exact Nat.succ_le_succ ih.length

end FastLDMI.Blocking.Forest
