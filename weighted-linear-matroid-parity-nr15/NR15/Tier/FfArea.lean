import NR15.Tier.FdBuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}


def field (n : ℕ) (u : Supply F) (t : Fin u.1.2.1) : Finset (Fin n) :=
  univ.filter fun a => active u t.val a.val

def shade (n : ℕ) (u : Supply F) : Finset (Fin n) :=
  univ.filter fun a => u.2.1 a.val

def chief (u : Supply F) (t : ℕ) := key u t (run u t)

def core (n : ℕ) (u : Supply F) (t : Fin u.1.2.1) : Finset (Fin n) :=
  block (field n u t) (run u t.val).1 (chief u t.val)

structure Plan (n : ℕ) (u : Supply F) : Prop where
  width : u.1.1 = n
  start : ∀ a : Fin n, u.2.2.1 a.val < n
  valid : ∀ t < u.1.2.1, pivot u t < n
  laminar : Lined (field n u)

variable {w v : Fin u.1.2.1}

@[simp] theorem in_field :
    a ∈ field n u w ↔ active u w.val a.val = true := by simp [field]

@[simp] theorem in_shade : a ∈ shade n u ↔ u.2.1 a.val = true := by simp [shade]
@[simp] theorem in_core : a ∈ core n u w ↔
    active u w.val a.val = true ∧ (run u w.val).1 a.val = chief u w.val := by
  simp [core,block]

theorem plan (e : u.1.1 = n) (f : ∀ a : Fin n, u.2.2.1 a.val < n)
    {L : Set (Fin n)} (h : (orderTag n u.1.2).Span 0 u.1.2.1 L) : Plan n u := by
  refine ⟨e,f,?_,⟨?_,?_⟩⟩
  · intro t a
    obtain ⟨i,b,_⟩ := h.active _ (Nat.zero_le t) a
    exact lt_of_eq_of_lt b i.isLt
  · intro t
    obtain ⟨i,_,d⟩ := h.active t.val (Nat.zero_le _) t.isLt
    exact ⟨i,in_field.mpr d⟩
  · intro t p a b
    rcases h.nested _ _ (Nat.zero_le t.val) (le_of_lt a) p.isLt with v|v
    · exact fun _ d => in_field.mpr (v _ (in_field.mp d))
    · exact False.elim (b (disjoint_left.mpr fun _ r s => v _ (in_field.mp r) (in_field.mp s)))

namespace Plan
variable (h : Plan n u)
include h

theorem next (a : Fin n) :
    (run u (t+1)).1 a.val =
      if active u t a.val then pivot u t else (run u t).1 a.val :=
  by rw [run_next];simp only [put,label,tab_in _ _ (show a.val < u.1.1 by rw [h.width];exact a.isLt)]

theorem limit (a : Fin n) (q : t ≤ u.1.2.1) : (run u t).1 a.val < n := by
  induction t with
  | zero => exact h.start a
  | succ t ih =>
    rw [h.next]
    split
    · exact h.valid t q
    · exact ih (Nat.le_of_succ_le q)

theorem same (d : a ∈ field n u w) (e : b ∈ field n u w) (s : w.val < p)
    (q : p ≤ u.1.2.1) : (run u p).1 a.val = (run u p).1 b.val := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [h.next,h.next]
    by_cases r : w.val = p
    · subst p;rw [ite_eq_left (in_field.mp d),ite_eq_left (in_field.mp e)]
    let j : Fin u.1.2.1 := ⟨p,q⟩
    have m : w < j := by change w.val < p;omega
    by_cases y : Disjoint (field n u w) (field n u j)
    · have i := disjoint_left.mp y d
      have k := disjoint_left.mp y e
      rw [ite_eq_right (fun t => i (in_field.mpr t)),ite_eq_right (fun t => k (in_field.mpr t))]
      exact ih m (Nat.le_of_succ_le q)
    · have f := h.laminar.overlap _ _ m y
      rw [ite_eq_left (in_field.mp (f d)),ite_eq_left (in_field.mp (f e))]

theorem counts (w : Fin u.1.2.1) :
    Represents (field n u w ∩ shade n u) (run u w.val).1 (code u w.val (run u w.val)) := by
  intro i a s
  rw [code,tab_in _ _ (show i.val < u.1.1 by rw [h.width];exact i.isLt)]
  simp only [mem_inter,in_field,in_shade,Bool.and_eq_true,h.width]
  split_ifs with d
  · simp [d]
  · simp [d,s.ne']

theorem elected (e : chief u w.val < n) :
    ∃ a : Fin n, a ∈ field n u w ∧ u.2.1 a.val = true ∧ (run u w.val).1 a.val = chief u w.val := by
  unfold chief key at e
  rw [h.width] at e
  obtain ⟨a,d⟩ := member (h.counts w) e
  obtain ⟨i,j⟩ := mem_filter.mp d
  obtain ⟨p,q⟩ := mem_inter.mp i
  refine ⟨a,p,in_shade.mp q,?_⟩
  change _ = vote u.1.1 _
  rw [h.width]
  exact j

theorem halves : Halves (field n u) (core n u) (shade n u) := by
  refine ⟨fun i => filter_subset _ _,?_⟩
  intro i j s m
  obtain ⟨a,g⟩ := h.laminar.live i
  have eq (b : Fin n) (d : b ∈ field n u i) := h.same d g s j.isLt.le
  by_cases q : (run u j.val).1 a.val = chief u j.val
  · exact Or.inl fun b d => mem_filter.mpr ⟨m d,(eq b d).trans q⟩
  · refine Or.inr ⟨disjoint_left.mpr fun b d y =>
      q ((eq b d).symm.trans (mem_filter.mp y).2),?_⟩
    have e := h.counts j
    have w := h.limit a j.isLt.le
    unfold chief key at q
    rw [h.width] at q
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (Fir.split e w q)
    intro b d
    obtain ⟨t,r⟩ := mem_inter.mp d
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨m t,r⟩,eq b t⟩

def forest (x : Option (Fin u.1.2.1)) := region h.laminar h.halves x

end Plan
end NR53.Recovery.Mid.Fir

