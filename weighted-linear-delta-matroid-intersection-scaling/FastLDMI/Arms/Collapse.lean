import FastLDMI.Arms.Peel

/-! # Equivalence of tier prefixes and ordinary one-arm choices -/
open Finset Sum LDMI
namespace FastLDMI.Arms.Track

variable {T G L K : Type} [DecidableEq G] {a : Track G L}
    {t : Finset T} {d : Finset L} [Field K] {B : Mat (Axes T L) K}

def relabel (f : L → L) : Axes T L → Axes T L
  | inr (inl x) => hub (f x)
  | v => v

theorem low {i : Axes T L} (m : i ∈ cross t (a.first d) (a.top d)) :
    ¬a.high i := by
  intro v
  obtain ⟨x,rfl,g⟩ := high_at v
  exact g.ne' (mem_first.mp (hub_cross.mp m)).2

omit [Field K] in
theorem relabel_row {f : L → L} (ok : ∀ x ∈ a.first d, a.group (f x) = a.group x)
    (c : a.Copies B) (i : Axes T L) (m : i ∈ cross t (a.first d) (a.top d))
    (j : Axes T L) : B (relabel f i) j = B i j := by
  rcases i with _|(x|_)
  · rfl
  · exact c _ _ (ok x (hub_cross.mp m)) j
  rfl

theorem relabel_cells {f : L → L} (ok : ∀ x ∈ a.first d, a.group (f x) = a.group x)
    (c : a.Copies B) (alt : Alt B) (i : Axes T L)
    (m : i ∈ cross t (a.first d) (a.top d))
    (j : Axes T L) (n : j ∈ cross t (a.first d) (a.top d)) :
    a.wire B i j = B (relabel f i) (relabel f j) := by
  rw [wire,if_neg (low m),if_neg (low n),relabel_row ok c i m,alt.skew i (relabel f j),
    relabel_row ok c j n,alt.skew i j]

namespace Prefix
variable (p : a.Prefix d)
include p

theorem reindex [DecidableEq L] :
    ∃ f : L → L, (∀ x ∈ a.first d, a.group (f x) = a.group x) ∧
      Set.InjOn f (a.first d) ∧ (a.first d).image f = a.top d := by
  classical
  have total : ∀ x : L, ∃ y, x ∈ a.first d → y ∈ a.top d ∧ a.group y = a.group x := by
    intro x
    by_cases hit : x ∈ a.first d
    · obtain ⟨y,m,e⟩ := top_exists (mem_first.mp hit).1 a
      exact ⟨y,fun _ => ⟨m,e⟩⟩
    exact ⟨x,fun h => (hit h).elim⟩
  choose f h using total
  refine ⟨f,fun x m => (h x m).2,?_,?_⟩
  · intro i m j n q
    exact p.first_unique m n ((h i m).2.symm.trans ((congrArg a.group q).trans (h j n).2))
  ext j
  constructor
  · intro v
    obtain ⟨x,m,rfl⟩ := mem_image.mp v
    exact (h x m).1
  intro v
  obtain ⟨x,m,g⟩ := p.first_exists (mem_top.mp v).1
  exact mem_image.mpr ⟨x,m,p.top_unique (h x m).1 v ((h x m).2.trans g)⟩

variable [DecidableEq L] [DecidableEq T] [Fintype L] [Fintype T]

theorem collapse (alt : Alt B) (c : a.Copies B) :
    Reg (a.wire B) (axes t d) ↔ Reg B (axes t (a.top d)) := by
  obtain ⟨f,g,k,e⟩ := p.reindex
  have inj : Set.InjOn (relabel (T := T) f) (cross t (a.first d) (a.top d)) := by
    rintro (x|(x|x)) m (y|(y|y)) n h <;> simp [relabel,hub] at h ⊢
    · exact h
    · exact k (hub_cross.mp m) (hub_cross.mp n) h
    exact h
  have img : (cross t (a.first d) (a.top d)).image (relabel f) = axes t (a.top d) := by
    ext i
    rcases i with x|(x|x) <;> simp [mem_image,Sum.exists,relabel,hub,cross]
    simpa only [mem_image,mem_first,mem_top] using
      (show x ∈ (a.first d).image f ↔ x ∈ a.top d by rw [e])
  rw [p.peel_all alt,Polar.reg_fold (j := relabel f) (B := B) (relabel_cells g c alt),
    and_iff_right inj,img]

end Prefix

theorem reg_iff [DecidableEq L] [DecidableEq T] [Fintype L] [Fintype T]
    (alt : Alt B) (c : a.Copies B) :
    Reg (a.wire B) (axes t d) ↔ a.Prefix d ∧ Reg B (axes t (a.top d)) := by
  constructor
  · intro r
    have p := reg_prefix alt c r
    exact ⟨p,(p.collapse alt c).mp r⟩
  exact fun r => (r.1.collapse alt c).mpr r.2

end FastLDMI.Arms.Track
