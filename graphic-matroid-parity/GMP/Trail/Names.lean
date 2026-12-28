import GMP.Trail.Setup
import GMP.Trail.Telescoping
import GMP.Panels.PhysicalIntervals
import GMP.Panels.PathValue
import GMP.Time.Search.Side

/-!
# From the frozen arrays to the parent table
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

def source (h : FrozenChart G s t k a) : Source := (a.codes,a.positions,h.charts)

structure Valid (h : FrozenChart G s t k a) (L : Library) : Prop extends Proper (source h) L where
  lineage : Change.Lineage G.matrix s t h.code

theorem packet_at (h : FrozenChart G s t k a) (x : Node n m) :
    packet (source h,num x) =
      (Probe.symbol (h.code x).1,num x,Probe.symbol (h.code x).2,
        h.level x,(raw h.charts (num x)).rank) := by
  simp only [packet,source,h.stores.reads,ite_eq_right (positive x).ne',Probe.encode]
  rfl

theorem key_at (h : FrozenChart G s t k a) (x : Node n m) :
    key (source h) (num x) = Probe.symbol (h.code x).1 := congrArg Prod.fst (packet_at h x)

theorem key_unit (h : FrozenChart G s t k a) (j : ℕ)
    (lt : j < (source h).1.size) (on : key (source h) j ≠ 0) :
    ∃ x i, num x = j ∧ (h.code x).1 = some i ∧ key (source h) j = num i := by
  have ne : j ≠ 0 := fun eq => on (by rw [eq]; rfl)
  rw [show (source h).1.size = Tree.capacity n m from h.stores.size] at lt
  obtain ⟨x,rfl⟩ : ∃ x : Node n m, num x = j := ⟨_,num_decode (Nat.pos_of_ne_zero ne) lt⟩
  rw [key_at] at on ⊢
  cases e : (h.code x).1 with
  | none => rw [e] at on; exact (on rfl).elim
  | some i => exact ⟨x,i,rfl,e,rfl⟩

theorem source_distinct (run : Change.Lineage G.matrix s t h.code) : Distinct (source h) where
  bound i hi := by
    by_cases eq : key (source h) i = 0
    · omega
    obtain ⟨x,u,_,_,p⟩ := key_unit h i hi eq
    rw [p,show (source h).1.size = Tree.capacity n m from h.stores.size]
    exact bound _
  unique i hi j hj ne same := by
    obtain ⟨x,u,rfl,a,k⟩ := key_unit h i hi ne
    obtain ⟨y,v,rfl,b,l⟩ := key_unit h j hj (same ▸ ne)
    have uv := Names.injective (k.symm.trans (same.trans l))
    subst v
    exact congrArg num ((h.codeForest run).unique a b)

theorem service :
    ∃ c, ∀ {n m k} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive} (h : FrozenChart G s t k a),
      Change.Lineage G.matrix s t h.code →
      Valid h (prepare (source h)).1 ∧
      (prepare (source h)).2 ≤ c*(1+Tree.capacity n m)*(1+Time.width (Tree.capacity n m)) := by
  obtain ⟨c,prep⟩ := prepare_spec
  refine ⟨c,?_⟩
  intro n m k G s t a h run
  obtain ⟨good,pay⟩ := prep _ (source_distinct run)
  rw [show (source h).1.size = Tree.capacity n m from h.stores.size] at pay
  exact ⟨⟨good,run⟩,pay⟩

namespace Valid

theorem size (ok : Valid h L) : L.2.2.1.size = Tree.capacity n m :=
  ok.stored.size.trans h.stores.size

theorem amount (ok : Valid h L) : L.2.1 = Time.width (Tree.capacity n m) := by
  rw [ok.high,show (source h).1.size = Tree.capacity n m from h.stores.size]

theorem codes (ok : Valid h L) (x : Node n m) :
    Probe.code L.1.1 (num x) = Probe.encode (h.code x) := by rw [ok.source]; exact h.stores.reads _

theorem get (ok : Valid h L) (eq : (h.code x).1 = some i) :
    slot L.2.2.1 (num i) =
      (num x,Probe.symbol (h.code x).2,h.level x,(raw h.charts (num x)).rank) := by
  have key_eq : key (source h) (num x) = num i := by rw [key_at,eq]; rfl
  have read := ok.stored.entry (num x)
    (show num x < (source h).1.size by rw [show (source h).1.size = _ from h.stores.size]; exact bound _)
    (by rw [key_eq]; exact (positive i).ne')
  rw [key_eq,packet_at] at read
  exact read

end Valid
end GMP.Trail
