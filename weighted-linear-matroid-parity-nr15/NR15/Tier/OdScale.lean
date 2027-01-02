import NR15.Tier.OcBonds
import NR15.Tier.GqUpper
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


structure Schedule (n : ℕ) (u : Supply F) (k : ℕ) where
  h : Plan n u
  band : Fin u.1.2.1 → Fin k
  low : Fin k → Fin u.1.2.1
  high : Fin k → Fin u.1.2.1
  beginAt : ∀ i, band (low i) = i
  endAt : ∀ i, band (high i) = i
  left : ∀ w, low (band w) ≤ w
  right : ∀ w, w ≤ high (band w)
  mono : Monotone band
  held : ∀ x y, band x = band y → pivot u x.val = pivot u y.val
  level : ∀ x y, band x = band y →
    field n u x ∩ shade n u = field n u y ∩ shade n u
  active : ∀ x, (field n u x ∩ shade n u).Nonempty
  pivot_in : ∀ x, ∃ a ∈ field n u x, pivot u x.val = a.val
  positive : ∀ x < u.1.2.1, 0 < time u x

namespace Schedule
variable (q : Schedule n u k) {c d : Fin k} {i j : Fin (2*k)}
include q

theorem compare (l : q.band w < q.band x) : w < x := by
  exact lt_of_not_ge (fun e => (q.mono e).not_gt l)

theorem earlier (l : c < d) : q.high c < q.low d :=
  q.compare (by rw [q.beginAt,q.endAt];exact l)

theorem le (c : Fin k) : q.low c ≤ q.high c :=
  by simpa only [q.beginAt] using q.right (q.low c)

theorem sub (l : w ≤ x) (e : q.band w = q.band x) : field n u w ⊆ field n u x := by
  rcases l.eq_or_lt with rfl | l
  · exact Subset.rfl
  apply q.h.laminar.overlap w x l
  obtain ⟨a,r⟩ := q.active w
  have g := (mem_inter.mp r).1
  rw [q.level w x e] at r
  exact fun d => disjoint_left.mp d g (mem_inter.mp r).1

theorem lower (w : Fin u.1.2.1) : field n u (q.low (q.band w)) ⊆ field n u w :=
  q.sub (q.left w) (q.beginAt _)

theorem upper (w : Fin u.1.2.1) : field n u w ⊆ field n u (q.high (q.band w)) :=
  q.sub (q.right w) (q.endAt _).symm

theorem apart (s : Disjoint (field n u w) (field n u x))
    (v : q.band w = q.band y) (v' : q.band x = q.band z) :
    Disjoint (field n u y) (field n u z) := by
  by_contra t
  have j : ¬ Disjoint (field n u y ∩ shade n u) (field n u z ∩ shade n u) := by
    rcases lt_trichotomy y z with h | rfl | h
    · obtain ⟨a,e⟩ := q.active y
      exact fun d => disjoint_left.mp d e (inter_subset_inter_right
        (q.h.laminar.overlap _ _ h t) e)
    · obtain ⟨a,e⟩ := q.active y
      exact fun d => disjoint_left.mp d e e
    · obtain ⟨a,e⟩ := q.active z
      exact fun d => disjoint_left.mp d
        (inter_subset_inter_right (q.h.laminar.overlap _ _ h (fun r => t r.symm)) e) e
  apply j
  rw [←q.level _ _ v,←q.level _ _ v']
  exact s.mono (inter_subset_left) (inter_subset_left)

theorem separate (s : Disjoint (field n u w) (field n u x)) : q.band w ≠ q.band x := by
  intro e
  obtain ⟨i,h⟩ := q.active w
  have p := (mem_inter.mp h).1
  rw [q.level _ _ e] at h
  exact disjoint_left.mp s p (mem_inter.mp h).1

omit q in
def lo (c : Fin k) : Fin (2*k) := ⟨2*c.val,by omega⟩

omit q in
def hi (c : Fin k) : Fin (2*k) := ⟨2*c.val+1,by omega⟩

omit q in
theorem dichotomy (i : Fin (2*k)) : ∃ c : Fin k, i = lo c ∨ i = hi c := by
  refine ⟨⟨i.val / 2,by omega⟩,?_⟩
  simp only [Fin.ext_iff,lo,hi]
  omega

def point (i : Fin (2*k)) :=
  let c : Fin k := ⟨i.val / 2,by omega⟩
  if i = lo c then q.low c else q.high c

@[simp] theorem point_lo (c : Fin k) : q.point (lo c) = q.low c := by
  unfold point
  dsimp only
  rw [show (⟨(lo c).val / 2,_⟩ : Fin k) = c by apply Fin.ext; simp only [lo];omega,ite_eq_left rfl]

@[simp] theorem point_hi (c : Fin k) : q.point (hi c) = q.high c := by
  unfold point
  dsimp only
  rw [show (⟨(hi c).val / 2,_⟩ : Fin k) = c by apply Fin.ext; simp only [hi];omega,
    ite_eq_right (by simp only [ne_eq,Fin.ext_iff,lo,hi];omega)]

end Schedule
end Fast
end NR53.Recovery.Mid.Fir
