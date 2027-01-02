import NR15.Tier.OeHalf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

namespace Schedule
variable (q : Schedule n u k) {c d : Fin k} {i j : Fin (2*k)}
include q

def base (w : Fin u.1.2.1) := q.low (q.band w)
def top (w : Fin u.1.2.1) := q.high (q.band w)
def index (w : Fin u.1.2.1) := if q.base w = w then lo (q.band w) else hi (q.band w)
def link (x w : Fin u.1.2.1) := if q.band w = q.band x then lo (q.band w) else q.index w

@[simp] theorem base_id (w : Fin u.1.2.1) : q.band (q.base w) = q.band w := q.beginAt _
@[simp] theorem top_id (w : Fin u.1.2.1) : q.band (q.top w) = q.band w := q.endAt _
@[simp] theorem band_idx (w : Fin u.1.2.1) : q.band (q.point (q.index w)) = q.band w := by
  unfold index
  split <;> simp only [q.point_lo,q.point_hi,q.endAt,q.beginAt]

theorem band_link (x w : Fin u.1.2.1) : q.band (q.point (q.link x w)) = q.band w := by
  unfold link
  split
  · rw [q.point_lo,q.beginAt]
  exact q.band_idx w

theorem predecessor (e : q.base w ≠ w) :
    ∃ x, w.val = x.val+1 ∧ q.band x = q.band w := by
  have a : q.base w < w := lt_of_le_of_ne (q.left w) e
  let x : Fin u.1.2.1 := ⟨w.val-1,by omega⟩
  refine ⟨x,by simp only [x,Fin.le_def];omega,le_antisymm (q.mono (by simp only [x,Fin.le_def];omega)) ?_⟩
  exact (q.base_id _).ge.trans (q.mono (by simp only [x,Fin.le_def];omega))

theorem is_earlier (e : w < x) : q.link x w < q.index x := by
  rcases (q.mono e.le).eq_or_lt with u | u
  · have s : q.base x ≠ x := by
      intro m
      exact e.not_ge (m ▸ (show q.base x ≤ w by unfold base; rw [←u];exact q.left _))
    rw [link,ite_eq_left u,index,ite_eq_right s,u]
    simp only [Fin.lt_def,lo,hi];omega
  rw [link,ite_eq_right u.ne,index,index]
  split_ifs <;> simp only [Fin.lt_def,lo,hi] <;> omega

theorem before_link (e : w < x) (s : field n u w ⊆ field n u x) :
    field n u (q.point (q.link x w)) ⊆ field n u (q.point (q.index x)) := by
  have l := q.point_mono (q.is_earlier e).le
  rcases l.eq_or_lt with b | b
  · rw [b]
  apply q.h.laminar.overlap _ _ b
  by_contra v
  have d := q.apart v (q.band_link x w) (q.band_idx x)
  obtain ⟨a,u⟩ := q.h.laminar.live w
  exact disjoint_left.mp d u (s u)

theorem marked (w : Fin u.1.2.1) :
    field n u w ⊆ field n u (q.point (q.index w)) := by
  unfold index
  split
  · next w₀ => rw [q.point_lo,show q.low _ = w from w₀]
  rw [q.point_hi]; exact q.upper w

theorem marked_apart (d : Disjoint (field n u w) (field n u x)) :
    Disjoint (q.fields (q.index w)) (q.fields (q.index x)) :=
  both (q.apart d (q.band_idx w).symm (q.band_idx x).symm)

theorem linked_apart (a : Fin u.1.2.1) (d : Disjoint (field n u w) (field n u x)) :
    Disjoint (q.fields (q.link a w)) (q.fields (q.link a x)) :=
  both (q.apart d (q.band_link a w).symm (q.band_link a x).symm)

theorem previous_mark (e : w.val = x.val+1) (v : q.band x = q.band w)
    {a : Fin n} (h : a ∈ field n u x) : mark u w.val a = pivot u w.val := by
  have b := q.held _ _ v
  rw [e] at b ⊢
  exact (q.h.next a).trans ((ite_eq_left (in_field.mp h)).trans b)

theorem previous_black (v : q.band x = q.band w)
    {a : Fin n} (h : a ∈ field n u w) (s : color u a = true) : a ∈ field n u x := by
  have z := mem_inter.mpr ⟨h,in_shade.mpr s⟩
  rw [←q.level _ _ v] at z
  exact (mem_inter.mp z).1

theorem crown (e : w.val = x.val+1) (v : q.band x = q.band w) :
    chief u w.val = pivot u w.val := by
  by_contra h
  have a : block (field n u w ∩ shade n u) (run u w.val).1 (pivot u w.val) =
      field n u w ∩ shade n u := by
    apply Finset.filter_true_of_mem
    intro i g
    exact q.previous_mark e v (q.previous_black v (mem_inter.mp g).1 (in_shade.mp (mem_inter.mp g).2))
  have m := Ne.symm h
  unfold chief key at m
  rw [q.h.width] at m
  have b := Fir.split (q.h.counts w) (q.h.valid _ w.isLt) m
  rw [a] at b
  have y := card_pos.mpr (q.active w)
  omega

end Schedule
end Fast
end NR53.Recovery.Mid.Fir
