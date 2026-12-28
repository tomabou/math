import GMP.Panels.SignalBoard

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

noncomputable def peers (r : Row n m) : Finset (Row n m) :=
  if P.on r then (h.order r).toFinset.filter P.on else {r}

theorem peers_mem (live : P.on r) : w ∈ P.peers r ↔ h.same r w ∧ P.on w := by
  rw [peers,ite_eq_left live,mem_filter,List.mem_toFinset,h.mem_order]

theorem peers_equal (live : P.on r) (next : P.on w) (same : h.same r w) :
    P.peers r = P.peers w := by
  rw [peers,peers,ite_eq_left live,ite_eq_left next,h.same_order same]

theorem peers_off (off : ¬P.on r) : P.peers r = {r} := ite_eq_right off

theorem peers_self (r : Row n m) : r ∈ P.peers r := by
  by_cases e : P.on r
  · exact (P.peers_mem e).mpr ⟨rfl,e⟩
  rw [P.peers_off e]
  exact mem_singleton_self _

theorem peers_single (low : (h.word r).kind < 3) : P.peers r = {r} := by
  by_cases e : P.on r
  · ext w
    simp only [P.peers_mem e,← h.mem_order,h.small_single low,List.mem_singleton,
      mem_singleton]
    exact and_iff_left_of_imp (fun eq => eq.symm ▸ e)
  exact P.peers_off e

theorem peers_low (low : h.rank r = 0) : P.peers r = {r} := by
  apply P.peers_single
  by_contra! e
  obtain ⟨_,_,⟨q,m,eq,t⟩⟩ := h.shell_at e
  exact (h.index_bounds t.1).1.ne'
    ((h.loc_rank t m).symm.trans ((congrArg h.rank eq).trans low))

theorem peers_rank (mem : w ∈ P.peers r) : h.rank w = h.rank r := by
  by_cases e : P.on r
  · exact (h.same_level ((P.peers_mem e).mp mem).1).symm
  rw [P.peers_off e] at mem
  exact congrArg h.rank (mem_singleton.mp mem)

theorem peers_up (live : P.on r) (e : h.unpack r = some (.inr d)) (mem : w ∈ P.peers r) :
    ∃ q, h.copy d.group d.step q ∧ h.loc d.group d.step (second r) q = w := by
  have same := ((P.peers_mem live).mp mem).1
  apply (h.same_loc (h.ready e) d.exit).mp
  exact (congrArg h.chief (h.at_loc e)).trans same

theorem peers_add (live : P.on r) (e : h.unpack r = some (.inr d))
    (valid : h.copy d.group d.step q) (enabled : P.on (h.loc d.group d.step (second r) q)) :
    h.loc d.group d.step (second r) q ∈ P.peers r := by
  apply (P.peers_mem live).mpr
  refine ⟨?_,enabled⟩
  exact (congrArg h.chief (h.at_loc e)).symm.trans
    ((h.same_loc (h.ready e) d.exit).mpr ⟨q,valid,rfl⟩)

end Scene

end GMP.Panels.FrozenChart
