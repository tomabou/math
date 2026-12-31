import NR53.RecoveryRegion

/-! Classes of positive parts. Each class is described just by its first and last sets of axes, the marked rows and the side of its pivot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def score (S : Finset I) (a : Bool) := 2*S.card + if a then 0 else 1

structure Grove (M : Finset I) (A B : K → Finset I) (b : K → Bool) : Prop where
  sub : ∀ x, A x ⊆ B x
  fix : ∀ x, A x ∩ M = B x ∩ M
  pos : ∀ x, (B x ∩ M).Nonempty
  compare : ∀ x y i, i ∈ B x → i ∈ B y → x = y ∨
    (B x ⊆ A y ∧ score (B x ∩ M) (b x) < score (B y ∩ M) (b y)) ∨
    (B y ⊆ A x ∧ score (B y ∩ M) (b y) < score (B x ∩ M) (b x))

namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I}

def height (M : Finset I) (B : K → Finset I) (b : K → Bool) (x : K) :=
  score (B x ∩ M) (b x)

def prior (M : Finset I) (B : K → Finset I) (b : K → Bool) (x y : K) :=
  B x ⊆ B y ∧ height M B b x < height M B b y

variable (h : Grove M A B b)
include h

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem compare' (t : i ∈ B x) (s : i ∈ B y) :
    x = y ∨ prior M B b x y ∨ prior M B b y x := by
  rcases h.compare x y i t s with e|⟨m,l⟩|⟨m,l⟩
  · exact .inl e
  · exact .inr (.inl ⟨m.trans (h.sub _),l⟩)
  · exact .inr (.inr ⟨m.trans (h.sub _),l⟩)

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem before (t : prior M B b x y) : B x ⊆ A y := by
  obtain ⟨i,l⟩ := h.pos x
  have k := (mem_inter.mp l).1
  rcases h.compare x y i k (t.1 k) with rfl|p|q
  · exact (lt_irrefl _ t.2).elim
  · exact p.1
  · exact (lt_asymm t.2 q.2).elim

omit [Fintype I] [DecidableEq K] in
theorem few : Fintype.card K ≤ 4*M.card+2 := by
  let L := univ.image fun x => B x ∩ M
  have e : Laminar L := by
    rintro X g Y j i r s
    obtain ⟨x,_,rfl⟩ := mem_image.mp g
    obtain ⟨y,_,rfl⟩ := mem_image.mp j
    rcases h.compare' (mem_inter.mp r).1 (mem_inter.mp s).1 with w|v|v
    · exact .inl (by rw [w])
    · exact .inl (inter_subset_inter_right v.1)
    exact .inr (inter_subset_inter_right v.1)
  have t := e.count (M:=M) (by
    intro X p
    obtain ⟨x,_,rfl⟩ := mem_image.mp p
    exact inter_subset_right)
  let f (x : K) := (B x ∩ M,b x)
  have l : Function.Injective f := by
    intro x y g
    have r := Prod.mk.inj g
    obtain ⟨i,v⟩ := h.pos x
    have o : i ∈ B y ∩ M := r.1 ▸ v
    have p : height M B b x = height M B b y := by unfold height;rw [r.1,r.2]
    rcases h.compare' (mem_inter.mp v).1 (mem_inter.mp o).1 with q|q|q
    · exact q
    · exact (q.2.ne p).elim
    exact (q.2.ne p.symm).elim
  have d : univ.image f ⊆ L ×ˢ (univ : Finset Bool) := by
    intro x g
    obtain ⟨z,_,rfl⟩ := mem_image.mp g
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ z),mem_univ _⟩
  have c := card_le_card d
  rw [card_image_of_injective _ l,card_product,card_univ,card_univ,Fintype.card_bool] at c
  omega

end Grove
end NR53.Packing
