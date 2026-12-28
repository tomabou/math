import GMP.Trail.Prefix

/-!
# Cutting a path at a level or at the edge of a set
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

def below (h : FrozenChart G s t k a) (j f : ℕ) (x : Node n m) :=
  h.level x < f ∧ x ∈ h.members j

instance (h : FrozenChart G s t k a) (j f : ℕ) : DecidablePred (below h j f) :=
  fun _ => by unfold below; infer_instance

def endpoint (L : Library) (i j f : ℕ) :=
  reaches L.2 (window L j f) i

namespace Valid

theorem prefix_closed (ok : Valid h L) (hi : h.family.keep k j) (f : ℕ) :
    Initial h.code (below h j f) :=
  fun l r m => ⟨lt_of_le_of_lt (h.arc_level ok.lineage l r) m.1,
    h.arc_inside ok.lineage hi l r m.2⟩

theorem accepts_iff (ok : Valid h L) (hi : h.family.keep k j)
    (first : (h.code x).1 = some i) (f : ℕ) :
    accepts L.2 (window L (h.CutId j) f) (num i) = true ↔ below h j f x := by
  simp only [accepts,window,ite_eq_right (positive i).ne',Bool.false_eq_true,↓reduceIte,
    ok.get first,ok.source,source,Bool.and_eq_true,decide_eq_true_eq,and_assoc,below]
  exact and_congr_right' (h.contains_raw hi _)

theorem step_prefix (ok : Valid h L) (hi : h.family.keep k j) (f : ℕ)
    {a b : List (Node n m × Node n m)}
    (walk : Walk h.code i (a ++ b)) (yes : ∀ z ∈ a, below h j f z.2)
    (no : ∀ z ∈ b, ¬below h j f z.2) :
    endpoint L (num i) (h.CutId j) f = front (ids b) := by
  have t := ok.follows walk
  have le := ok.length walk
  rw [show ids (a++b) = ids a ++ ids b from List.map_append] at t le
  apply boundary ok.ready t le
  · intro r m
    obtain ⟨⟨p,y⟩,mem,rfl⟩ := List.mem_map.mp m
    exact (ok.accepts_iff hi (walk.item (List.mem_append_left _ mem)) f).mpr (yes _ mem)
  intro r m
  obtain ⟨⟨p,y⟩,mem,rfl⟩ := List.mem_map.mp m
  exact Bool.eq_false_iff.mpr fun e =>
    no _ mem ((ok.accepts_iff hi (walk.item (List.mem_append_right _ mem)) f).mp e)

theorem clipped (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (hi : h.family.keep k j) (f : ℕ) (u : Node n m) :
    (∑ x, h.pathMark i x * (if below h j f x then glyph (h.code x) u else 0)) =
      atom i u + unitOf (endpoint L (num i) (h.CutId j) f) u := by
  obtain ⟨l,walk⟩ := ok.real live
  obtain ⟨a,b,rfl,yes,no,sum⟩ := walk.prefix_sum (ok.prefix_closed hi f)
  rw [ok.path walk,walk.weighted (h.codeForest ok.lineage),sum,ok.step_prefix hi f walk yes no]

end Valid
end GMP.Trail
