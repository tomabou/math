import Rank2.Forest.Connected
import Rank2.Forest.Permanent
import Rank2.Forest.Frozen

/-!
# Contraction of all requested edges in one pass

At most one surviving external witness per old tree suffices. A permanent
record, when present, takes priority over that witness. Both directions
of the orientation of every potential edge are tested. The plan stores
only the resulting finite labels, so connected components and a spanning
tree can be fixed before generating the rest of that branch.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge
open scoped Classical

variable {m : ℕ} {I J K : Type} [Field K] {F : Atlas m I}
    {C : Mid m K} {b : Right m K} {R : Matrix (Line m) J K}

structure Plan (F : Atlas m I) where
  active : Support m
  locked : I → Bool
  outer : I → Option (Fin m × Fin m)
  join : I → Bool

namespace Plan
variable (P : Plan F)

/-- Directed records. -/
def arc (u v : Fin m) :=
  (∃ i, F.set i v = true ∧ v ≠ (F.tree i).root ∧ u = (F.tree i).parent v) ∨
  (∃ i, P.outer i = some (u,v) ∧ P.join i = true)

def link (u v : Fin m) := P.arc u v ∨ P.arc v u

abbrev Roots := Graph.Roots P.link P.active

abbrev area (r : P.Roots) := Graph.component P.link r.val

def preserve (A : Support m) (T : Tree A) (F : Atlas m I) : Tree A :=
  if h : ∃ i, F.set i = A then h.choose_spec ▸ F.tree h.choose else T

def tree (r : P.Roots) : Tree (P.area r) :=
  preserve _ (Graph.tree P.link r.val) F

def fromLocked (r : P.Roots) :=
  ∃ i, P.locked i = true ∧ P.area r (F.tree i).root = true

def fromOutside (r : P.Roots) :=
  ∃ i u v, P.outer i = some (u,v) ∧ P.area r u = true ∧ P.area r v = false

def available (r : P.Roots) := ¬P.fromLocked r ∧ ¬P.fromOutside r

def select (ok : P.Roots → Bool) (r : P.Roots) := ok r && decide (P.available r)

def build (b : Right m K) (ok : P.Roots → Bool) :=
  assemble P.active P.area P.tree b (P.select ok)

structure Legal : Prop where
  old : Covers F
  extendsOld : Inside F.active P.active
  outer : ∀ i u v, P.outer i = some (u,v) →
    F.set i u = true ∧ P.active v = true ∧ F.set i v = false

variable {P}

theorem Legal.arc (h : P.Legal) {u v : Fin m} (he : P.arc u v) :
    P.active u = true ∧ P.active v = true := by
  rcases he with ⟨i,hi,_,rfl⟩|⟨i,hi,_⟩
  · exact ⟨h.extendsOld _ (h.old.inside i _ ((F.tree i).stays _ hi)),
      h.extendsOld _ (h.old.inside i _ hi)⟩
  · obtain ⟨hu,hv,_⟩ := h.outer i u v hi
    exact ⟨h.extendsOld _ (h.old.inside i _ hu),hv⟩

theorem Legal.graph (h : P.Legal) : Graph.Valid P.active P.link :=
  ⟨fun _ _ he => Or.symm he,fun _ _ he =>
    he.elim (fun e => (h.arc e).2) (fun e => (h.arc e).1)⟩

theorem Legal.root (h : P.Legal) (i : I) :
    ∃ r : P.Roots, P.area r (F.tree i).root = true :=
  h.graph.root (h.extendsOld _ (h.old.inside i _ (F.tree i).mem))

def Legal.home (h : P.Legal) (i : I) := (h.root i).choose

theorem Legal.home_mem (h : P.Legal) (i : I) :
    P.area (h.home i) (F.tree i).root = true := (h.root i).choose_spec

theorem inherit (i : I) (r : P.Roots) (hr : P.area r (F.tree i).root = true) :
    Inside (F.set i) (P.area r) := by
  refine (F.tree i).descend (P := fun v => P.area r v = true) hr ?_
  intro v hv hn hp
  have he : P.link ((F.tree i).parent v) v := .inl (.inl ⟨i,hv,hn,rfl⟩)
  exact (Graph.mem ..).mpr (((Graph.mem ..).mp hp).trans ⟨1,.single he⟩)

theorem Legal.keeps (h : P.Legal) (i : I) :
    Inside (F.set i) (P.area (h.home i)) := inherit i _ (h.home_mem i)

theorem Legal.carries (h : P.Legal) (b : Right m K) (ok : P.Roots → Bool) :
    Carries F (P.build b ok) h.home :=
  ⟨h.old,⟨h.graph.partition.inside,h.graph.partition.cover,h.graph.partition.apart⟩,h.keeps⟩

theorem Legal.locked (h : P.Legal) {i : I} (hi : P.locked i = true)
    (ok : P.Roots → Bool) : P.select ok (h.home i) = false := by
  have he : P.fromLocked (h.home i) := ⟨i,hi,h.home_mem i⟩
  simp [select,available,he]

theorem Legal.outside (h : P.Legal) {i : I} {u v : Fin m} (hi : P.outer i = some (u,v))
    (he : F.set i = P.area (h.home i)) (ok : P.Roots → Bool) :
    P.select ok (h.home i) = false := by
  obtain ⟨hu,_,hv⟩ := h.outer i u v hi
  have hf : P.fromOutside (h.home i) := ⟨i,u,v,hi,he ▸ hu,he ▸ hv⟩
  simp [select,available,hf]

structure Sound (P : Plan F) (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K)
    (ok : P.Roots → Bool) : Prop extends P.Legal where
  live : Live P.active b
  inactive : ∀ i, P.active i = false → ∀ j c, R (i,j) c = 0
  oldOriented : ∀ i, (F.tree i).Oriented C b
  lock : ∀ i, P.locked i = true → Permanent (F.set i) C R
  request : ∀ i u v, P.outer i = some (u,v) →
    Exterior C (actual R) u v ∧ (P.join i = true ↔ orient C b u v ≠ 0 ∧ orient C b v u ≠ 0)
  screen : ∀ r, P.available r → (ok r = true ↔ Screen (P.area r) C b R)

variable {ok : P.Roots → Bool}

theorem Sound.arc (h : P.Sound C b R ok) {u v : Fin m} (he : P.arc u v) :
    orient C b u v ≠ 0 ∧ orient C b v u ≠ 0 := by
  rcases he with ⟨i,hi,hn,rfl⟩|⟨i,hi,hj⟩
  · exact h.oldOriented i v hi hn
  · exact (h.request i _ _ hi).2.mp hj

theorem Sound.oriented (h : P.Sound C b R ok) (r : P.Roots) :
    (P.tree r).Oriented C b := by
  have ho : (Graph.tree P.link r.val).Oriented C b :=
    Graph.tree_oriented (fun _ _ he => he.elim h.arc (fun e => (h.arc e).symm)) r.val
  unfold tree preserve
  by_cases he : ∃ i, F.set i = P.area r
  · rw [dite_eq_left he]
    have castOriented {A B : Support m} {T : Tree A} (hT : T.Oriented C b)
        (e : A = B) : (e ▸ T : Tree B).Oriented C b := by subst B; exact hT
    exact castOriented (h.oldOriented _) he.choose_spec
  · rw [dite_eq_right he]
    exact ho

theorem Sound.unavailable (h : P.Sound C b R ok) (r : P.Roots) (he : ¬P.available r) :
    Obstruction P.active (P.area r) (P.tree r) C b R := by
  by_cases hf : P.fromLocked r
  · obtain ⟨i,hi,hr⟩ := hf
    exact ((h.lock i hi).mono (inherit i _ hr)).obstruct
  have hg : P.fromOutside r := by_contra fun hn => he ⟨hf,hn⟩
  obtain ⟨i,u,v,hi,hu,hv⟩ := hg
  have he' := (h.outer i u v hi).2.1
  obtain ⟨hc,hj⟩ := h.request i u v hi
  refine .external hu he' hv hc ?_
  by_contra! hn
  have hl : P.link u v := .inl (.inr ⟨i,hi,hj.mpr hn⟩)
  have hm : P.area r v = true := (Graph.mem ..).mpr
    (((Graph.mem ..).mp hu).trans ⟨1,.single hl⟩)
  rw [hv] at hm
  contradiction

theorem Sound.valid [Fintype J] {v : Matrix J Unit K} (h : P.Sound C (R*v) R ok) :
    (P.build (R*v) ok).Valid C (R*v) R := by
  apply assemble_valid h.graph.partition h.live h.inactive h.oriented
  · intro r hr
    simp only [select,Bool.and_eq_true,decide_eq_true_eq] at hr
    exact (h.screen r hr.2).mp hr.1
  · intro r hr
    by_cases he : P.available r
    · apply screening_failure _ (fun u hu => h.live _ (h.graph.partition.inside r u hu))
      intro hs
      simp [select,he,(h.screen r he).mpr hs] at hr
    · exact h.unavailable r he

end Plan
end Rank2.Forest
