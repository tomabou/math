import FastLDMI.Crane.Slots
import FastLDMI.Fen.Frame

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}


def way (S : Slots U) (h : U) : Track U U :=
  ⟨S.hub,fun i => if S.hub i = h then 0 else S.height i - 1⟩

def ghost (S : Slots U) (h i : U) := S.hub i ≠ h ∧ 1 < S.height i
instance : Decidable (ghost S h i) := by unfold ghost; infer_instance

@[simp] theorem level_pos : 0 < (way S h).level i ↔ ghost S h i := by
  unfold ghost way
  simp only
  split <;> simp_all <;> omega

structure Roster (S : Slots U) (h : U) (l : List U) : Prop where
  nodup : l.Nodup
  mem : ∀ i, i ∈ l ↔ ghost S h i

structure Plan (S : Slots U) (h : U) (l : List U) (r : Fin l.length → U) : Prop
    extends Roster S h l where
  prev : ∀ y, S.hub (l.get y) = S.hub (r y) ∧ S.height (l.get y) = S.height (r y) + 1

abbrev V (l : List U) := U ⊕ Fin l.length

def tag (S : Slots U) (l : List U) (i : U) : V l :=
  if m : i ∈ l then inr ⟨l.idxOf i,List.idxOf_lt_length_iff.mpr m⟩ else inl (S.hub i)

def hub (S : Slots U) (l : List U) : V l → V l := Sum.elim (tag S l) inr
def proj (l : List U) : V l → U := Sum.elim id l.get
def aux (l : List U) : Finset (V l) := (∅ : Finset U).disjSum univ

theorem frame (l : List U) : Fen.Frame (aux l) inl (proj l) := by
  refine ⟨fun i => by simp [aux],fun i => rfl,?_⟩
  rintro (i|i) n
  · rfl
  simp [aux] at n

def lift (l : List U) (f : U → K) := Fen.fill (aux l) (proj l) f
@[simp] theorem lift_left (i : U) : lift l f (inl i) = f i := Fen.Frame.val (d:=frame l) i
@[simp] theorem lift_right (y : Fin l.length) : lift l f (inr y) = 0 :=
  Fen.clean _ _ _ _ (by simp [aux])
@[simp] theorem hub_left (i : U) : hub S l (inl i) = tag S l i := rfl
@[simp] theorem hub_right (y : Fin l.length) : hub S l (inr y) = inr y := rfl

variable {r : Fin l.length → U} {t : Plan S h l r} {y : Fin l.length}

def form (l : List U) (r : Fin l.length → U) (B : Matrix U U K) : Matrix (V l) (V l) K :=
  Matrix.of (Sum.elim
    (fun i => Sum.elim (B i) (fun y => if i = r y then 1 else 0))
    (fun y => Sum.elim (fun i => if i = r y then -1 else 0) (fun _ => 0)))

def price (l : List U) (r : Fin l.length → U) (q : U → ℤ) : V l → ℤ :=
  Sum.elim q (fun y => -q (r y))

def mate (l : List U) (r : Fin l.length → U) : V l → V l :=
  Sum.elim inl (fun y => inl (r y))

theorem tag_ghost (m : i ∈ l) : ∃ y, l.get y = i ∧ tag S l i = inr y :=
  ⟨_,List.idxOf_get (List.idxOf_lt_length_iff.mpr m),dif_pos m⟩

theorem tag_low (m : i ∉ l) : tag S l i = inl (S.hub i) := dif_neg m

namespace Plan
include t

theorem high (y : Fin l.length) : ghost S h (l.get y) := (t.mem _).mp (List.get_mem _ _)

theorem label (y : Fin l.length) : tag S l (l.get y) = inr y := by
  obtain ⟨z,e,b⟩ := tag_ghost (S:=S) (List.get_mem l y)
  rw [b,t.nodup.get_inj_iff.mp e]

theorem present : i ∈ l ↔ 0 < (way S h).level i := (t.mem _).trans level_pos.symm

theorem base (u : S.hub i = h) : tag S l i = inl h :=
  (tag_low (fun m => ((t.mem i).mp m).1 u)).trans (congrArg inl u)

include w

theorem small (u : S.hub i = i) : i ∉ l :=
  fun m => by
    have b := ((t.mem i).mp m).2
    rw [(tall (w:=w) i).mpr u] at b
    omega

theorem fixed (v : V l) : hub S l (hub S l v) = hub S l v := by
  rcases v with i|y
  · simp only [hub_left]
    by_cases m : i ∈ l
    · obtain ⟨y,_,b⟩ := tag_ghost (S:=S) m
      rw [b,hub_right]
    rw [tag_low m,hub_left,tag_low (small (w:=w) (t:=t) (w.fixed _)),w.fixed]
  rfl

theorem native : hub S l (inl i) = inl i ↔ S.hub i = i := by
  rw [hub_left]
  constructor
  · intro a
    by_cases m : i ∈ l
    · obtain ⟨y,_,b⟩ := tag_ghost (S:=S) m
      rw [b] at a; contradiction
    exact inl.inj ((tag_low m).symm.trans a)
  intro e;rw [tag_low (small (w:=w) (t:=t) e),e]

end Plan

end
end FastLDMI.Crane
