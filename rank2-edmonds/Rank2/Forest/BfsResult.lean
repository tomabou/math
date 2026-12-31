import Rank2.Forest.BfsExplore

/-! Read off the least root of each connected component, the shortest
distance from it and the least predecessor on a shortest path. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

structure Result (E : Fin m → Fin m → Prop) (f : Fin m → Ticket m) : Prop where
  roots : ∀ r, first E r ↔ (f r).root = r
  members : ∀ r, first E r → ∀ v, Reach E r v ↔ (f v).root = r
  depth : ∀ v, (f v).depth = dist E (f v).root v
  self : ∀ v, (f v).root = v → (f v).parent = v
  parent : ∀ v, (f v).root ≠ v →
    (f (f v).parent).root = (f v).root ∧ E (f v).parent v ∧
      (f v).depth = (f (f v).parent).depth + 1
  least : ∀ u v, E u v → (f v).depth = (f u).depth + 1 → (f v).parent ≤ u

variable {e : Cables m d} {s : Scan m} {u v : Fin m} {k : ℕ}

theorem Complete.same (h : Complete e s) (hw : Walk (edge e) u v k) :
    (s.label u).root = (s.label v).root ∧ (s.label v).depth ≤ (s.label u).depth + k := by
  induction hw with
  | origin => exact ⟨rfl,le_rfl⟩
  | step _ he ih =>
    have hh := h.good _ _ he
    exact ⟨ih.1.trans hh.root,hh.short.trans (Nat.succ_le_succ ih.2)⟩

theorem Complete.base (h : Complete e s) (v : Fin m) :
    (s.label (s.label v).root).depth = 0 := by
  suffices ∀ n a, (s.label a).depth = n → (s.label (s.label a).root).depth = 0 from
    this _ v rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    have hp := (h.valid a).path
    rw [ha] at hp
    have he : ∀ x y, Walk (edge e) x y 0 → x = y := by
      intro x y z
      cases z
      rfl
    rw [he _ _ hp,ha]
  | succ n ih =>
    intro a ha
    rcases (h.valid a).via with ⟨hne,_⟩|⟨_,hr,_,hd⟩
    · rw [hne] at ha
      contradiction
    · rw [← hr]
      exact ih _ (Nat.succ.inj (hd.symm.trans ha))

theorem Complete.depth (h : Complete e s) (v : Fin m) :
    (s.label v).depth = dist (edge e) (s.label v).root v := by
  have hw := (h.valid v).path
  have hreach : Reach (edge e) (s.label v).root v := ⟨_,hw⟩
  have he := (h.same hreach.shortest).2
  rw [h.base,zero_add] at he
  exact le_antisymm he hw.lower

theorem Complete.roots (h : Complete e s) (hs : ∀ u v, edge e u v → edge e v u)
    (r : Fin m) : first (edge e) r ↔ (s.label r).root = r := by
  constructor
  · intro hr
    have hv : Reach (edge e) (s.label r).root r := ⟨_,(h.valid r).path⟩
    exact le_antisymm (h.valid r).first (hr _ (hv.symm hs))
  · intro hr v hv
    rw [← hr,(h.same hv.shortest).1]
    exact (h.valid v).first

theorem Complete.result (h : Complete e s) (hs : ∀ u v, edge e u v → edge e v u) :
    Result (edge e) s.label := by
  refine ⟨h.roots hs, ?_,h.depth,?_,?_,fun _ _ he => (h.good _ _ he).least⟩
  · intro r hr a
    constructor
    · intro he
      exact (h.same he.shortest).1.symm.trans ((h.roots hs r).mp hr)
    · intro he
      rw [← he]
      exact ⟨_,(h.valid a).path⟩
  · intro a he
    have hd := h.depth a
    rw [he,Graph.zero] at hd
    rcases (h.valid a).via with ⟨_,hp⟩|⟨_,_,_,hp⟩
    · exact hp
    · omega
  · intro a ha
    rcases (h.valid a).via with ⟨hd,_⟩|⟨_,hp,he,hd⟩
    · have hw := (h.valid a).path
      rw [hd] at hw
      have he : ∀ x y, Walk (edge e) x y 0 → x = y := by
        intro x y z
        cases z
        rfl
      exact (ha (he _ _ hw)).elim
    · exact ⟨hp,he,hd⟩

theorem result [NeZero m] [NeZero d] (e : Cables m d)
    (hs : ∀ u v, edge e u v → edge e v u) : Result (edge e) (sweep e).label :=
  (complete e hs).result hs


end Rank2.Forest.Bfs
