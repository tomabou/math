import FastLDMI.Motion.Stable

/-!
# A certified decision from each execution of the static scan
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j : V}
  {q : V → ℤ} {c : ℤ} {s : State (H V) K} {d : Decision V K}

def Fixed (m : V → V) (d : Decision V K) :=
  ∀ i, d.mode i = .full → (∀ j, d.group j = d.group i → m j = m i) → d.group i = m i

theorem Base.fixed (u : Base m B t) (w : Stopped m B t) (x : s.Closed u.proper.model)
    (g : s.Stable (problem m B t)) : Fixed m (plan m B t s) := by
  intro i f h
  have n : i ∉ t := fun p => by simp [plan,Motion.lower,p] at f
  have p : s.mode (inl i) = .full := by simpa [plan,Motion.lower,n] using f
  have a (j) (z : s.tag j = s.tag (inl i)) :
      (problem m B t).hub j = (problem m B t).hub (inl i) := by
    cases j with
    | inl j =>
      have y := (u.group_iff w x).mpr z
      have e : j ∉ t := fun b => n ((u.reserved w x y b).symm ▸ b)
      simp [problem,head,n,e,h j y]
    | inr j =>
      obtain ⟨k,_,q⟩ := u.real w x.valid n
      rw [u.artificial_tag w x,q] at z; contradiction
  simp [plan,Motion.lower,g _ p a,problem,head,n,erase]

structure Plan (m : V → V) (B : Matrix V V K) (t : Finset V)
    (q : V → ℤ) (c : ℤ) (d : Decision V K) : Prop where
  input : Current m B t q c
  bound : Respects (-q) q B
  shape : Shape m t d
  fixed : Fixed m d
  graded : Grading q c d
  clear : Clear m d (tight q B)
  power : CompleteGroups shape (tight q B)

theorem Current.run [DecidableEq K] (e : Current m B t q c)
    (b : Respects (-q) q B) (v : Stopped m (tight q B) t) (axis : Axis (H V)) :
    Plan m B t q c (plan m (tight q B) t (output axis (problem m (tight q B) t))) := by
  have x := Scan.complete e.base.proper.facts axis
  exact ⟨e,b,e.base.shape v x,e.base.fixed v x (Scan.stable e.base.proper _),
    e.base.grading v x e.priced (e.priced.run e.base.proper axis),
    e.base.clear v x,e.base.power v x⟩

namespace Plan
variable (e : Plan m B t q c d)
include e

theorem feasible : Respects (-(d.next m q 1)) (d.next m q 1) (d.outer B) :=
  one_step e.bound e.input.alt e.shape e.graded e.clear

theorem alt : Alt (d.outer B) := d.outer_alt e.input.alt e.shape

theorem local_ready (i : V) (f : d.mode i = .full) (p : d.group i = i) :
    Ready (Bundle.atV d.group i q) (⟨i,p⟩ : Part d.group i) (Bundle.atV d.group i d.row) ∧
      exactRow (Bundle.atV d.group i q) (⟨i,p⟩ : Part d.group i) (Bundle.atV d.group i d.row) =
        Bundle.atV d.group i d.row := by
  have k (j : Part d.group i) (n : d.row j.val ≠ 0) : q i = q j.val := by
    rw [← e.graded.mono n,j.property]
  constructor
  · exact ⟨show d.row i = 1 from p ▸ e.shape.normal f,fun j n => (k j n).le⟩
  ext j; rw [exactRow]
  split; rfl
  rename_i z
  exact Eq.symm (by by_contra n; exact z (k j n))

theorem formation {I : Type} [Fintype I] [DecidableEq I]
    (i : V) (f : d.mode i = .full) (p : d.group i = i)
    {g : Part d.group i → I} {T : Table.Tables g K} {a : Heads g}
    (m' : ∀ j, (Port.hub a j).val = m j.val)
    (u : ∀ j, (T j).Good (a j))
    (y : (Table.join g T).q = Bundle.atV d.group i q) :
    Table.Formation g T a (B.submatrix Subtype.val Subtype.val)
      (⟨i,p⟩ : Part d.group i) (Bundle.atV d.group i d.row) := by
  obtain ⟨r,x⟩ := e.local_ready i f p
  have z : Port.hub a = localHead e.shape i := funext fun j => Subtype.ext (m' j)
  refine ⟨u,⟨fun _ => e.input.alt.diag _,fun _ _ => e.input.alt.skew _ _⟩,?_,by rw [y]; exact r,?_⟩
  · rw [y]; intro j k n; exact e.bound n
  rw [y,x,z]
  exact e.power i f p

end Plan
end FastLDMI.Motion
