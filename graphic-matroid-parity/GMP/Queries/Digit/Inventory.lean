import GMP.Queries.Digit.Records
import Mathlib.Data.Multiset.Bind

/-!
# Inventory of all records maintained by one reduction

The logical multiset at a stage can be presented in any order to
the next one. Its representative records and its adjacent pairs are
formed in the actual insertion order at the current stage.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Structures.GroupBy

variable {A R : Type} {M F j d N : ℕ} {f : A → List R} {xs : List (Row A)}
  {r g : R → Bit} {p : ℕ → Bit}

def expand (f : A → List R) (s : Multiset (Row A)) :=
  s.bind fun x => ((render f x).rows : Multiset R)

theorem expand_mem {s : Multiset (Row A)} {a : R} :
    a ∈ expand f s ↔ ∃ x ∈ s, a ∈ (render f x).rows := by
  rw [expand,Multiset.mem_bind]
  simp

theorem expand_card {s : Multiset (Row A)} (h : Legal M F j N f s) :
    (expand f s).card ≤ s.card * 2^j := by
  induction s using Multiset.induction_on with
  | empty => simp [expand]
  | cons x s ih =>
    have k := h.shrink (show s ≤ x ::ₘ s from Multiset.le_cons_self _ _)
    have b := (h.good x (by simp)).2.short
    specialize ih k
    simp only [expand,Multiset.cons_bind,Multiset.card_add,Multiset.coe_card,
      Multiset.card_cons,Nat.succ_mul] at *
    omega

theorem tips_card : (tips F j N xs).card ≤ N*F := by
  have b (k : ℕ) : (gather k (name F (F^j)) heads xs).card ≤ k := by
    induction k with
    | zero => simp [gather]
    | succ k ih =>
      unfold gather at *
      rw [all_succ,Multiset.card_add]
      apply Nat.add_le_add ih
      cases part (name F (F^j)) xs k <;> simp [heads]
  exact b _

theorem next_card (pos : 0 < F) (h : Legal M F j N f (↑xs)) :
    (next F j N xs).card ≤ (xs : Multiset (Row A)).card := by
  have k := congrArg (Multiset.map slot) (all_items (xs := xs) (h.key pos))
  have sub : (next F j N xs).map slot ≤ (xs : Multiset (Row A)).map slot := by
    refine le_trans ?_ k.le
    unfold next gather
    rw [all_map,all_map]
    exact all_le fun _ _ => pairs_le _
  simpa only [Multiset.card_map] using Multiset.card_le_card sub

theorem carry_mem {a : R} (pos : 0 < F) (h : a ∈ expand (both f) (next F j N xs)) :
    a ∈ expand f (↑xs) := by
  obtain ⟨x,hx,hax⟩ := expand_mem.mp h
  obtain ⟨y,hy,z,hz,rfl,_⟩ := next_mem pos f hx
  simp only [render_tie,join,List.mem_append,List.mem_reverse] at hax
  exact expand_mem.mpr (hax.elim (fun t => ⟨y,hy,t⟩) (fun t => ⟨z,hz,t⟩))

theorem pairs_propagate {x : Row A}
    (init : score r (render f x) = 0)
    (tail : ∀ w ∈ pairs (x::xs), score r (render (both f) w) = 0) :
    ∀ y ∈ x::xs, score r (render f y) = 0 := by
  induction xs generalizing x with
  | nil => simpa using init
  | cons y s ih =>
    rw [pairs_cons,Multiset.forall_mem_cons] at tail
    have next := tail.1
    rw [render_tie,score_join,init,zero_add] at next
    exact List.forall_mem_cons.mpr ⟨init,ih next tail.2⟩

theorem inventory_zero (pos : 0 < F) (h : Legal M F j N f (↑xs))
    (init : ∀ i ∈ expand f (tips F j N xs), r i = 0)
    (tail : ∀ w ∈ next F j N xs, score r (render (both f) w) = 0) :
    ∀ y ∈ (xs : Multiset (Row A)), score r (render f y) = 0 := by
  intro y hy
  let k := name F (F^j) y
  let l := part (name F (F^j)) xs k
  have bound : k < N*F := h.key pos y hy
  have start : ∀ w ∈ heads l, score r (render f w) = 0 := fun w hw =>
    score_zero r _ fun i hi => init i (expand_mem.mpr ⟨w,all_mem.mpr ⟨k,bound,hw⟩,hi⟩)
  have step : ∀ w ∈ pairs l, score r (render (both f) w) = 0 :=
    fun w hw => tail w (all_mem.mpr ⟨k,bound,hw⟩)
  have member : y ∈ l := mem_part.mpr ⟨hy,rfl⟩
  suffices ∀ z ∈ l, score r (render f z) = 0 from this y member
  clear member
  cases el : l with
  | nil => simp
  | cons x s => rw [el] at start step; exact pairs_propagate (start x (by simp [heads])) step

inductive Shape (F N : ℕ) : {A : Type} → ℕ → ℕ → (A → List R) →
    Multiset (Row A) → Multiset R → Multiset (Walk R) → Prop
  | last {A : Type} (j : ℕ) (f : A → List R) (s : Multiset (Row A)) :
      Shape F N j 0 f s 0 (s.map (render f))
  | level {A : Type} {j d : ℕ} {f : A → List R} {P : Multiset R} {W : Multiset (Walk R)}
      (xs : List (Row A)) (tail : Shape F N (j+1) d (both f) (next F j N xs) P W) :
      Shape F N j (d+1) f (↑xs) (expand f (tips F j N xs) + P) W

end GMP.Queries.Digit.Dynamic
