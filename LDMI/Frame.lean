import LDMI.Sets

/-! Fixed, disjoint index sorts. A flower is named by its bud b. Its
tip has index mate b. A position only has meaning during its lifetime. -/
open Finset
open scoped symmDiff
namespace LDMI

structure Frame (V : Type*) where
  mate : V → V
  real : Finset V
  req : Finset V
  bank : Finset V

namespace Frame
variable {V : Type*} [DecidableEq V] (f : Frame V)

def aux (J : Finset V) := J ∪ J.image f.mate
def core (J : Finset V) := f.real ∪ f.aux J
def live (J S : Finset V) := f.core J ∪ S

structure Ok : Prop where
  inv : Function.Involutive f.mate
  paired : Paired f.mate f.real
  sep : Disjoint f.real f.req
  fresh : Disjoint (f.aux f.bank) (f.real ∪ f.req)
  tags : Disjoint f.bank (f.bank.image f.mate)

variable {f} {x y b : V} {J P S : Finset V}

theorem Ok.exchange (a : f.Ok) : f.mate x = y ↔ x = f.mate y :=
  ⟨fun e => (a.inv x).symm.trans (congrArg f.mate e),
    fun e => (congrArg f.mate e).trans (a.inv y)⟩

theorem Ok.aux_iff (a : f.Ok) : x ∈ f.aux J ↔ x ∈ J ∨ f.mate x ∈ J := by
  rw [aux, mem_union, mem_image]
  constructor
  · rintro (h | ⟨z,hz,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [a.inv])
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨_,h,a.inv x⟩

theorem Ok.mate_aux (a : f.Ok) : f.mate x ∈ f.aux J ↔ x ∈ f.aux J := by
  rw [a.aux_iff, a.aux_iff, a.inv, or_comm]

theorem Ok.mate_real (a : f.Ok) : f.mate x ∈ f.real ↔ x ∈ f.real :=
  ⟨fun h => a.inv x ▸ a.paired.mem h, fun h => a.paired.mem h⟩

theorem Ok.tag (a : f.Ok) (hb : b ∈ f.bank) : f.mate b ∉ f.bank :=
  disjoint_left.mp a.tags.symm (mem_image_of_mem _ hb)

theorem Ok.ne (a : f.Ok) (hb : b ∈ f.bank) : f.mate b ≠ b :=
  fun e => a.tag hb (e.symm ▸ hb)

theorem Ok.bud (a : f.Ok) (hb : b ∈ f.bank) (sub : J ⊆ f.bank) :
    b ∈ f.aux J ↔ b ∈ J :=
  a.aux_iff.trans (or_iff_left fun h => a.tag hb (sub h))

theorem Ok.tip (a : f.Ok) (hb : b ∈ f.bank) (sub : J ⊆ f.bank) :
    f.mate b ∈ f.aux J ↔ b ∈ J :=
  a.mate_aux.trans (a.bud hb sub)

theorem aux_mono (f : Frame V) (h : P ⊆ J) : f.aux P ⊆ f.aux J :=
  union_subset_union h (image_mono f.mate h)

theorem core_mono (f : Frame V) (h : P ⊆ J) : f.core P ⊆ f.core J :=
  union_subset_union (Subset.refl _) (f.aux_mono h)

theorem aux_bud (f : Frame V) (h : b ∈ J) : b ∈ f.aux J := mem_union_left _ h
theorem aux_tip (f : Frame V) (h : b ∈ J) : f.mate b ∈ f.aux J :=
  mem_union_right _ (mem_image_of_mem _ h)

theorem Ok.aux_disjoint (a : f.Ok) (sub : J ⊆ f.bank) :
    Disjoint (f.aux J) (f.real ∪ f.req) := a.fresh.mono_left (f.aux_mono sub)

theorem Ok.aux_real (a : f.Ok) (sub : J ⊆ f.bank) :
    Disjoint (f.aux J) f.real := (a.aux_disjoint sub).mono_right subset_union_left

theorem Ok.aux_req (a : f.Ok) (sub : J ⊆ f.bank) :
    Disjoint (f.aux J) f.req := (a.aux_disjoint sub).mono_right subset_union_right

theorem Ok.core_req (a : f.Ok) (sub : J ⊆ f.bank) :
    Disjoint (f.core J) f.req := disjoint_union_left.mpr ⟨a.sep,a.aux_req sub⟩

theorem Ok.unused (a : f.Ok) (sub : J ⊆ f.bank) (ss : S ⊆ f.req)
    (hb : b ∈ f.bank) (hn : b ∉ J) : b ∉ f.live J S ∧ f.mate b ∉ f.live J S := by
  have p := (a.bud hb sub).not.mpr hn
  have q := (a.tip hb sub).not.mpr hn
  have ba := disjoint_left.mp a.fresh (f.aux_bud hb)
  have ta := disjoint_left.mp a.fresh (f.aux_tip hb)
  unfold live core; grind

@[simp] theorem aux_empty (f : Frame V) : f.aux ∅ = ∅ := by simp [aux]
@[simp] theorem aux_insert (f : Frame V) (b : V) (J : Finset V) :
    f.aux (insert b J) = insert b (insert (f.mate b) (f.aux J)) := by
  simp only [aux,image_insert]; ext; grind

theorem aux_union (f : Frame V) (J P : Finset V) :
    f.aux (J ∪ P) = f.aux J ∪ f.aux P := by
  simp only [aux,image_union]; ext; grind

theorem Ok.aux_sdiff (a : f.Ok) (j : J ⊆ f.bank) (p : P ⊆ f.bank) :
    f.aux (J \ P) = f.aux J \ f.aux P := by
  ext i
  simp only [mem_sdiff, a.aux_iff]
  by_cases hi : i ∈ f.bank
  · have := a.tag hi; grind
  · grind

theorem Ok.aux_card (a : f.Ok) (sub : J ⊆ f.bank) :
    (f.aux J).card = 2 * J.card := by
  have hd := a.tags.mono sub (image_mono f.mate sub)
  rw [aux,card_union_of_disjoint hd,card_image_of_injective _ a.inv.injective]
  omega

theorem Ok.aux_paired (a : f.Ok) (sub : J ⊆ f.bank) : Paired f.mate (f.aux J) := by
  refine ⟨fun _ h => a.mate_aux.mpr h, fun i _ => a.inv i, ?_⟩
  intro i hi
  rcases a.aux_iff.mp hi with h|h
  · exact a.ne (sub h)
  · intro e; exact a.ne (sub h) (congrArg _ e)

variable {W : Type*} [AddCommGroup W]

theorem Ok.sum_aux (a : f.Ok) (sub : J ⊆ f.bank) (v : V → W) :
    ∑ i ∈ f.aux J, v i = ∑ b ∈ J, (v b + v (f.mate b)) := by
  have hd := a.tags.mono sub (image_mono f.mate sub)
  rw [aux, sum_union hd, sum_image a.inv.injective.injOn, sum_add_distrib]

end Frame
end LDMI
