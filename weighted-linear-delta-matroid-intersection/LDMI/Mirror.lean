import LDMI.Prune
import LDMI.Cleave

/-! Each potential auxiliary index has a reserved copy. The cut labels
are permanent during an augmentation. The copy and the original have
identical incidences, before the old pair is discarded. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {f : Frame V} {d : Dual V W} {c : V → V} {a : V → W}
  {x y i j k h b : V} {P Q J L : Finset V}
set_option linter.unusedSectionVars false

structure Mirror (f : Frame V) (c : V → V) : Prop where
  inv : Function.Involutive c
  free : ∀ i ∈ f.aux f.bank, c i ∉ f.live f.bank f.req

def Frame.source (f : Frame V) (c : V → V) (i : V) :=
  if i ∈ f.live f.bank f.req then i else c i

def Frame.wide (f : Frame V) (c : V → V) (P J : Finset V) :=
  P ∪ (f.aux J).image c

def Frame.turn (f : Frame V) (c : V → V) (J : Finset V) (i : V) :=
  if i ∈ f.aux J ∨ c i ∈ f.aux J then c i else i

def Dual.wing (d : Dual V W) (f : Frame V) (c : V → V) (h : V) :=
  univ.filter fun i => f.source c i ∈ d.inside h

def Dual.lifted (d : Dual V W) (f : Frame V) (c : V → V) (a : V → W) : Dual V W :=
  ⟨d.cuts,d.wing f c,d.q,a⟩

@[simp] theorem Dual.mem_wing : i ∈ d.wing f c h ↔ f.source c i ∈ d.inside h := by
  simp [Dual.wing]

theorem Dual.lifted_distance (d : Dual V W) (f : Frame V) (c : V → V) (a : V → W) (x y : V) :
    (d.lifted f c a).distance x y = d.distance (f.source c x) (f.source c y) := by
  simp [Dual.distance,Dual.lifted]

theorem Ordinary.space (o : Ordinary I r) :
    r.live I.f ⊆ I.f.live I.f.bank I.f.req :=
  union_subset_union (I.f.core_mono o.lam.bank) o.req

theorem Ordinary.source (o : Ordinary I r) (hi : i ∈ r.live I.f) :
    I.f.source c i = i := if_pos (o.space hi)

theorem Ordinary.wing (o : Ordinary I r) (hi : i ∈ r.live I.f) :
    i ∈ r.d.wing I.f c h ↔ i ∈ r.d.inside h := by rw [Dual.mem_wing,o.source hi]

theorem Ordinary.inter_wing (o : Ordinary I r) (hs : P ⊆ r.live I.f) (h : V) :
    P ∩ r.d.wing I.f c h = P ∩ r.d.inside h := by
  ext i
  simp only [mem_inter]
  exact and_congr_right fun hi => o.wing (hs hi)

@[simp] theorem Frame.wide_empty (f : Frame V) (c : V → V) (P : Finset V) :
    f.wide c P ∅ = P := by simp [wide]

theorem Frame.wide_insert (f : Frame V) (c : V → V) (P : Finset V) (b : V) (J : Finset V) :
    f.wide c P (insert b J) = insert (c b) (insert (c (f.mate b)) (f.wide c P J)) := by
  simp only [wide,aux_insert,image_insert]; grind

theorem Frame.sub_wide (f : Frame V) (c : V → V) (P J : Finset V) :
    P ⊆ f.wide c P J := subset_union_left

theorem Frame.wide_mono (f : Frame V) (c : V → V) (u : P ⊆ Q) (v : J ⊆ L) :
    f.wide c P J ⊆ f.wide c Q L := union_subset_union u (image_mono c (f.aux_mono v))

namespace Mirror
variable (e : Mirror f c)
include e

theorem source (hi : i ∈ f.aux f.bank) : f.source c (c i) = i := by
  rw [Frame.source,if_neg (e.free _ hi),e.inv]

theorem wing (hi : i ∈ f.aux f.bank) :
    c i ∈ d.wing f c h ↔ i ∈ d.inside h := by rw [Dual.mem_wing,e.source hi]

theorem not_aux (hi : i ∈ f.live f.bank f.req) : c i ∉ f.aux f.bank :=
  fun h => e.free _ h (by rwa [e.inv])

theorem wide_old (hi : i ∈ f.live f.bank f.req) (hj : J ⊆ f.bank) :
    i ∈ f.wide c P J ↔ i ∈ P := by
  rw [Frame.wide,mem_union,or_iff_left]
  rintro g
  obtain ⟨u,hu,rfl⟩ := mem_image.mp g
  exact e.free u (f.aux_mono hj hu) hi

theorem wide_copy (sub : P ⊆ f.live f.bank f.req) (hi : i ∈ f.aux f.bank) :
    c i ∈ f.wide c P J ↔ i ∈ f.aux J := by
  rw [Frame.wide,mem_union,or_iff_right (fun h => e.free i hi (sub h))]
  simp [mem_image,e.inv.injective.eq_iff]

theorem turn_inv (J : Finset V) : Function.Involutive (f.turn c J) := by
  intro i
  have := e.inv i
  unfold Frame.turn
  split <;> grind

theorem turn (hi : i ∈ f.live f.bank f.req) (hj : J ⊆ f.bank) :
    f.turn c J i = if i ∈ f.aux J then c i else i := by
  have n : c i ∉ f.aux J := fun g => e.not_aux hi (f.aux_mono hj g)
  simp [Frame.turn,n]

theorem unturn (hi : i ∈ f.live f.bank f.req) (hj : J ⊆ f.bank) :
    f.source c (f.turn c J i) = i := by
  rw [e.turn hi hj]
  split
  · exact e.source (f.aux_mono hj ‹_›)
  · exact if_pos hi

theorem turn_image (sub : P ⊆ f.live f.bank f.req) (hj : J ⊆ f.bank) :
    P.image (f.turn c J) = (P \ f.aux J) ∪ (P ∩ f.aux J).image c := by
  ext i
  simp only [mem_image,mem_union,mem_sdiff,mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [e.turn (sub hi) hj]
    split
    · exact Or.inr ⟨_,⟨hi,‹_›⟩,rfl⟩
    · exact Or.inl ⟨hi,‹_›⟩
  · rintro (⟨m,n⟩|⟨i,⟨m,n⟩,rfl⟩)
    · exact ⟨_,m,by rw [e.turn (sub m) hj,if_neg n]⟩
    · exact ⟨_,m,by rw [e.turn (sub m) hj,if_pos n]⟩
end Mirror

end LDMI
