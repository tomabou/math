import LDMI.During

/-! After an internal update every maximal new cut has positive
price, so no ordinary zero expansion is needed. Only a completed old
cut is released. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {k h b : V} {δ : W} {J : Finset V} {U : V → Menu V}
set_option linter.unusedSectionVars false

structure Updated (I : Problem V K W) (r : State V K W) (J : Finset V)
    (U : V → Menu V) (h : V) : Prop extends During I r J U h where
  clean : ∀ k ∈ r.d.top (r.d.cuts \ J), 0 < r.d.q k

theorem During.move (a : During I r J t.guide h) (f : Forest I r (.inner h) t)
    (w : Width I r (.inner h) t δ) :
    Updated I (r.move (.inner h) t δ) J t.guide h := by
  let s := r.move (.inner h) t δ
  have old : Ordinary I s := (f.move_correct w).toOrdinary
  have keep : ∀ k ∈ r.d.cuts \ J, Keeps I.f r s k := by
    intro k hk
    by_cases m : k ∈ r.d.below h
    · exact f.move_keeps m δ
    exact f.remote_menu (mem_sdiff.mp hk).1 (a.toPool.disjoint a.now hk m)
  have pool : Pool I s J t.guide :=
    ⟨old,a.sub,a.up,fun _ hk => f.seeded_outer w (a.sub hk) (a.old_off hk) (a.seeds _ hk),
      fun _ hk => (keep _ hk).ready (a.equip _ hk),a.cap⟩
  have pos : ∀ k ∈ r.d.top (r.d.cuts \ J), 0 < s.d.q k := by
    intro k hk
    by_cases m : k ∈ r.d.below h
    · exact f.forward_up w ((a.seeds h a.now).covers f w (a.local_top hk m))
    have n : k ≠ h := fun e => (mem_sdiff.mp (Dual.mem_top.mp hk).1).2 (e.symm ▸ a.now)
    unfold s
    rw [f.outside_price m n]
    exact a.remote k hk m
  refine ⟨⟨pool,a.now,a.bottom,?_,fun _ hk _ => pos _ hk⟩,pos⟩
  intro k hk n
  rw [f.outside_price (a.old_off hk) n]
  exact a.rest k hk n

namespace Updated
variable (a : Updated I r J U h)
include a
local notation "s" => r.expand I.f h

theorem again (p : 0 < r.d.q h) : Pending I r J U := by
  refine ⟨a.toPool,?_,a.clean⟩
  intro k hk
  by_cases n : k = h
  · rwa [n]
  exact a.rest k hk n

theorem remaining : (s).d.cuts \ J.erase h = r.d.cuts \ J := by
  have n := a.now
  change r.d.cuts.erase h \ J.erase h = _
  grind

theorem release (zero : r.d.q h = 0) : Pending I s (J.erase h) U := by
  have e : Expand I r h := ⟨a.toOrdinary,a.cut,zero⟩
  have sub : J.erase h ⊆ (s).d.cuts := erase_subset_erase h a.sub
  have off : ∀ k ∈ r.d.cuts \ J, h ∉ r.d.inside k := fun _ hk g =>
    (mem_sdiff.mp hk).2 (a.up _ a.now _ (mem_sdiff.mp hk).1 g)
  have back : ∀ k ∈ r.d.cuts \ J, k ∈ (s).d.cuts :=
    fun _ hk => (mem_sdiff.mp ((a.remaining.symm ▸ hk) : _ ∈ (s).d.cuts \ J.erase h)).1
  refine ⟨⟨e.ordinary,sub,?_,fun _ hk => e.seeded (sub hk) (a.seeds _ (mem_erase.mp hk).2),
    ?_,(card_le_card (erase_subset ..)).trans a.cap⟩,?_,?_⟩
  · intro k hk i hi m
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1,a.up _ (mem_erase.mp hk).2 _ (e.oldcut hi) (e.before m)⟩
  · rw [a.remaining]
    exact fun k hk => (e.keeps (back k hk) (off k hk)).ready (a.equip k hk)
  · intro k hk
    exact a.rest k (mem_erase.mp hk).2 (mem_erase.mp hk).1
  intro k hk
  rw [a.remaining] at hk
  obtain ⟨m,p⟩ := Dual.mem_top.mp hk
  apply a.clean _
  exact Dual.mem_top.mpr ⟨m,fun i hi t => p i hi (by
    rw [(e.keeps (back _ hi) (off _ hi)).inside]; exact t)⟩

end Updated
end LDMI
