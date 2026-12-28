import GMP.Trail.Project

/-!
# Two original labels suffice on every level of every frozen set
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

theorem isolate (h : FrozenChart G s t k a) (i x u : Node n m) (j f : ℕ) :
    h.pathMark i x * (if below h j f x then glyph (h.code x) u else 0) +
    h.pathMark i x * (if below h j (f+1) x then glyph (h.code x) u else 0) =
      if x ∈ h.members j then
        (if h.level x = f then h.pathMark i x * glyph (h.code x) u else 0)
      else 0 := by
  by_cases mem : x ∈ h.members j
  · rcases lt_trichotomy (h.level x) f with lt|eq|gt
    · simp [below,mem,lt,lt.trans (Nat.lt_succ_self f),lt.ne,CharTwo.add_self_eq_zero]
    · simp [below,mem,eq]
    simp [below,mem,gt.not_gt,gt.ne',not_lt_of_ge (Nat.succ_le_of_lt gt)]
  simp [below,mem]

theorem Valid.layer (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (hi : h.family.keep k j) (f : ℕ) (u : Node n m) :
    unitOf (endpoint L (num i) (h.CutId j) f) u +
      unitOf (endpoint L (num i) (h.CutId j) (f+1)) u =
    ∑ x ∈ h.members j, if h.level x = f then h.pathMark i x * glyph (h.code x) u else 0 := by
  have eq : (h.members j) = Finset.univ.filter (fun x => x ∈ h.members j) := by ext; simp
  conv => rhs; rw [eq,Finset.sum_filter]
  simp_rw [← isolate]
  rw [Finset.sum_add_distrib,ok.clipped live hi f,ok.clipped live hi (f+1),
    add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

theorem Valid.project_value (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (hi : h.family.keep k j) (f : ℕ) :
    let z := (project (L,num i,h.CutId j,f)).1
    z.1 = L ∧ ∀ u, unitOf z.2.1 u + unitOf z.2.2 u =
      ∑ x ∈ h.members j, if h.level x = f then h.pathMark i x * glyph (h.code x) u else 0 := by
  rw [project_eq]
  exact ⟨rfl,ok.layer live hi f⟩

end GMP.Trail
