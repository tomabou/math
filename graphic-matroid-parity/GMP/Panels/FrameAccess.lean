import GMP.Panels.Frame

/-!
# Lifting all ordinary and short-search contracts through a frame
-/

namespace GMP.Panels.Commit.Frame

open GMP.Cost Colors Dispatch Stack

variable {S W : Type} {n : ℕ} {D : Service S} {B : Board (Fin n)}
  {C : Catalog D.directory n} {u : Front (Fin n)} {i j : Fin n}
  (seed : Front (Fin n)) (ok : W → Prop) (credit : W → ℕ)

theorem regular (h : RegularAccess D B u i j C) :
    RegularAccess (service W D) B u i j (catalog C seed ok credit) := by
  refine ⟨⟨?_⟩,?_⟩
  · intro s valid a lt ban
    obtain ⟨next,r⟩ := h.1.correct _ valid.2 a lt ban
    exact ⟨⟨valid.1,next⟩,r⟩
  · intro s valid a lt ban
    exact add_credit (h.2 _ valid.2 a lt ban) _

theorem limited (h : LimitedAccess D B u i j C) :
    LimitedAccess (service W D) B u i j (catalog C seed ok credit) := by
  refine ⟨h.1,h.2.confined,?_,?_⟩
  · intro s valid
    obtain ⟨next,r,c⟩ := h.2.inside _ valid.2
    exact ⟨⟨valid.1,next⟩,r,add_credit c _⟩
  · intro s valid x hx nx
    obtain ⟨next,r,c⟩ := h.2.outside _ valid.2 x hx nx
    exact ⟨⟨valid.1,next⟩,r,add_credit c _⟩

theorem access {tag : Bool × Bool} (h : Access D B u i j C tag) :
    Access (service W D) B u i j (catalog C seed ok credit) tag := by
  unfold Access at h ⊢
  split_ifs at h ⊢ <;> first | exact limited seed ok credit h | exact regular seed ok credit h

theorem supports (h : Supports D B C) : Supports (service W D) B (catalog C seed ok credit) := by
  refine ⟨h.levels,?_⟩
  intro u s valid acc i j reach req pos
  obtain ⟨next,choice,pay⟩ := h.classify _ _ valid.2 acc i j reach req pos
  exact ⟨⟨valid.1,next⟩,access seed ok credit choice,add_credit pay _⟩

variable {q : Directory S} {C₀ : Catalog q n} {L : Short.Guide B}
  {H : Short.Tools S} {I : Short.Inspect S}

def protocol (P : Short.Protocol L C₀ H I) :
    Short.Protocol L (catalog C₀ seed ok credit) (tools W H) (query W I) where
  levels := P.levels
  spare z := P.spare z.2
  unresolved z := P.unresolved z.2
  unit := P.unit
  initial := fun u _ v => P.initial u _ v.2
  discard := fun u _ v => P.discard u _ v.2
  unite := fun u _ v => P.unite u _ v.2
  inspect := by
    intro u s valid acc i j ready pos
    obtain ⟨next,plan,persist,issue,count,pay⟩ := P.inspect _ _ valid.2 acc i j ready pos
    exact ⟨⟨valid.1,next⟩,plan,persist,issue,count,add_credit pay _⟩
  repair := by
    intro u s valid t miss justified
    obtain ⟨next,count,pay⟩ := P.repair _ _ valid.2 t miss justified
    refine ⟨⟨valid.1,next⟩,count,?_⟩
    simp only [tools,carry,editRun,frame,catalog]
    omega

end GMP.Panels.Commit.Frame
