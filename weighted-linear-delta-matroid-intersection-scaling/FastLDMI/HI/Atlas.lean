import FastLDMI.HI.Ledger

/-!
# A laminar record of all block interiors

The interior is the whole non-root block except its bud. Every
recorded interior is covered by a current one, and live records are in
one-to-one correspondence with the current entrances.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y : V T I R} {H X Y P Q : Finset (V T I R)}
    {j : R} {k : I}
    {L : Ledger (V T I R)} {s t : LogItem (V T I R)}

omit [Fintype T] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
@[simp] theorem in_realSet : k ∈ realSet H ↔ fst k ∈ H := by simp [realSet,fst]

omit [Fintype T] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem real_mono (h : P ⊆ Q) : realSet P ⊆ realSet Q :=
  fun _ m => in_realSet.mpr (h (in_realSet.mp m))

def Board.zone (B : Board T I R K) (e : V T I R) := (B.block e).erase e

structure Atlas (B : Board T I R K) (L : Ledger (V T I R)) : Prop where
  proper : ∀ s ∈ L, ProperCut B.used s.zone
  inhabited : ∀ s ∈ L, (realSet s.zone).Nonempty
  current : ∀ s ∈ L, s.live = true → s.name ∈ B.heads ∧ s.zone = B.zone s.name
  active : ∀ e ∈ B.heads, ∃ s ∈ L, s.live = true ∧ s.name = e
  covered : ∀ s ∈ L, ∃ e ∈ B.heads, s.zone ⊆ B.zone e
  distinct : (L.map LogItem.zone).Nodup
  laminar : ∀ s ∈ L, ∀ t ∈ L, s.zone ⊆ t.zone ∨ t.zone ⊆ s.zone ∨ Disjoint s.zone t.zone
  growth : ∀ s ∈ L, ∀ t ∈ L, s.zone ⊂ t.zone → realSet s.zone ⊂ realSet t.zone

theorem Board.zone_owner (h : i ∈ B.zone e) : B.owner i = e :=
  (B.mem_block.mp (mem_of_mem_erase h)).2

theorem Board.zone_separate (ne : e ≠ f) : Disjoint (B.zone e) (B.zone f) :=
  disjoint_left.mpr fun _ a b => ne ((Board.zone_owner a).symm.trans (Board.zone_owner b))

namespace Atlas
variable (z : Atlas B L)
include z

theorem nonempty (m : s ∈ L) : s.zone.Nonempty := by
  obtain ⟨k,p⟩ := z.inhabited _ m
  exact ⟨fst k,in_realSet.mp p⟩

theorem live_zone (m : s ∈ L) (live : s.live = true) (hi : i ∈ s.zone) :
    s.name = B.owner i := by
  rw [(z.current _ m live).2] at hi
  exact (Board.zone_owner hi).symm

theorem covering (m : s ∈ L) : ∃ t ∈ L, t.live = true ∧ s.zone ⊆ t.zone := by
  obtain ⟨e,he,p⟩ := z.covered _ m
  obtain ⟨t,mt,live,eq⟩ := z.active _ he
  exact ⟨t,mt,live,by rw [(z.current _ mt live).2,eq]; exact p⟩

theorem tick : Atlas B (Ledger.tick L) := by
  constructor
  · intro r m
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
    exact z.proper s h
  · intro r m
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
    exact z.inhabited s h
  · intro r m
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
    exact z.current s h
  · intro e he
    obtain ⟨r,m,a,k⟩ := z.active _ he
    exact ⟨_,List.mem_map_of_mem m,a,k⟩
  · intro r m
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp m
    exact z.covered s h
  · simpa only [Ledger.tick,List.map_map,Ledger.advance,Function.comp_def] using z.distinct
  · intro i hi j hj
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hi
    obtain ⟨t,n,rfl⟩ := List.mem_map.mp hj
    exact z.laminar s m t n
  intro i hi j hj
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp hi
  obtain ⟨t,n,rfl⟩ := List.mem_map.mp hj
  exact z.growth s m t n

variable [Field K]

theorem labelled (h : Forest B d) (m : s ∈ L) : s.zone ⊆ B.assigned := by
  obtain ⟨e,he,sub⟩ := z.covered _ m
  intro i hi
  obtain ⟨n,k⟩ := mem_erase.mp (sub hi)
  exact (h.outer _ he).contents _ k n

theorem clear (h : Forest B d) (n : x ∉ B.assigned) : Clear (Ledger.cuts L) x := by
  intro r mr
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp mr
  exact fun bad => n (z.labelled h m bad)

end Atlas
end FastLDMI.HI
