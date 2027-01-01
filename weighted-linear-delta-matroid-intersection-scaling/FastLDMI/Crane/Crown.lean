import FastLDMI.Crane.Equiv
import FastLDMI.Shoal.Mark

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


def star (S : Slots U) (h : U) (l : List U) :=
  if 2 < (fiber S h).card then native l (fiber S h) else ∅

def arms (S : Slots U) (h : U) (l : List U) (M : List (V l)) :=
  if 2 < (fiber S h).card then M else []

structure Crown (S : Slots U) (h : U) (l : List U) (M : List (V l)) : Prop where
  occ : ∀ i, i ∈ M ↔ ∃ j, i = inl j ∧ S.hub j = h ∧ j ≠ h
  sorted : M.Pairwise (fun i j => S.height (proj l j) < S.height (proj l i))

variable {M : List (V l)} {c : Crown S h l M} {b : V l}

@[simp] theorem star_left : inl i ∈ star S h l ↔ 2 < (fiber S h).card ∧ S.hub i = h := by
  unfold star;split <;> simp_all [native]

@[simp] theorem star_right : inr y ∉ star S h l := by unfold star;split <;> simp [native]

theorem arm_list : b ∈ arms S h l M ↔ 2 < (fiber S h).card ∧ b ∈ M := by
  unfold arms;split <;> simp_all

include w in
theorem heavy_eq (m : S.hub i = h) (n : S.hub j = h) (u : i ≠ h) (v : j ≠ h)
    (small : ¬2 < (fiber S h).card) : i = j :=
  card_le_one_iff.mp (show ((fiber S h).erase h).card ≤ 1 from
    by rw [card_erase_of_mem (fiber_mem.mpr w.heavy)];omega)
    (mem_erase.mpr ⟨u,fiber_mem.mpr m⟩) (mem_erase.mpr ⟨v,fiber_mem.mpr n⟩)

attribute [local instance 2000] instBEqOfDecidableEq
namespace Crown
include c

theorem left : inl i ∈ M ↔ S.hub i = h ∧ i ≠ h := by simp [c.occ]
theorem right : inr y ∉ M := by simp [c.occ]

theorem nd : M.Nodup := c.sorted.imp (fun l eq => by rw [eq] at l; exact lt_irrefl _ l)

theorem full (w₀ : S.hub h = h) (b : V l) :
    b ∈ inl h :: M ↔ b ∈ native l (fiber S h) := by
  rcases b with i|y
  · rw [List.mem_cons,left (c:=c)]
    simp only [inl.injEq,native,mem_image,inl.injEq,exists_eq_right,fiber_mem]
    by_cases n : i = h <;> simp_all
  simp [c.occ,native]

theorem nodup : (inl h :: M).Nodup :=
  List.nodup_cons.mpr ⟨fun m => ((left (c:=c)).mp m).2 rfl,nd (c:=c)⟩

theorem prefer {b' : V l} (m : b ∈ M) (n : b' ∈ M) (e : M.idxOf b < M.idxOf b') :
    S.height (proj l b') < S.height (proj l b) := by
  have r := List.idxOf_lt_length_iff.mpr m
  have s := List.idxOf_lt_length_iff.mpr n
  have g := List.pairwise_iff_get.mp c.sorted ⟨_,r⟩ ⟨_,s⟩ e
  simpa only [List.idxOf_get r,List.idxOf_get s] using g

include w
theorem length : M.length+1 = (fiber S h).card := by
  have z : (inl h :: M).toFinset = native l (fiber S h) := by
    ext b;rw [List.mem_toFinset,full (c:=c) w.heavy]
  have g := List.toFinset_card_of_nodup (nodup (c:=c))
  rw [z,
    native,card_image_of_injective _ Sum.inl_injective] at g
  exact g.symm

end Crown

end
end FastLDMI.Crane
