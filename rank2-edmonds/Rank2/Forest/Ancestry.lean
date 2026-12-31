import Rank2.Forest.Carry
import Rank2.Forest.Shaped

/-!
# Deciding which terminal panel is used before the final line test
All extra rows to insert are known from structural changes and the
movement ledger. This definition does not use the final selected flags.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {O Y Z : Memory m p}
    {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {S : Finset Y.nodes} {H : Tracks O Y}

theorem Draft.Loyal.holds (h : P.Loyal) (z : P.Report) (a : Fin m → Fin 2) :
    Tracks.Holds (Z := contract z a) P.home := by
  intro i hi
  have hf : P.plan.fromLocked (P.home i) := ⟨i,h i hi,P.legal.home_mem i⟩
  obtain ⟨e,he⟩ := sealed z hf
  change (deliver z (P.home i)).locked = true
  rw [he]
  rfl

namespace Tracks

def evolve (H : Tracks O Y) (S : Finset Y.nodes) (h : P.Loyal) (z : P.Report)
    (a : Fin m → Fin 2) : Tracks O (Draft.contract z a) :=
  H.nextAt S (Draft.carries z a) (h.holds z a)

def extra (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft J) :=
  H.extras S P.home P.shape

def paid (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft J) :=
  H.banked ∪ H.extra S P

theorem evolved_bank (H : Tracks O Y) (S : Finset Y.nodes)
    (h : P.Loyal) (z : P.Report) (a : Fin m → Fin 2) :
    (H.evolve S h z a).banked = H.paid S P := rfl

theorem extra_le (H : Tracks O Y) (S : Finset Y.nodes) (z : P.Report) (a : Fin m → Fin 2) :
    (H.extra S P).card ≤ S.card + 2*drop Y (Draft.contract z a) :=
  (H.extras_le (Z := Draft.contract z a) S P.home).trans
    (Nat.add_le_add_left (Draft.account z a).growth _)

theorem unused {i : O.nodes} (hi : i ∉ H.paid S P) :
    H.stays S P.home P.shape i := by
  have hu := Finset.notMem_union.mp hi
  exact by_contra fun hn => hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hn⟩)

/-- Use the previous probe for an unchanged tree. -/
def reuse (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft J) (r : P.Nodes) :=
  ∃ i, i ∉ H.paid S P ∧ P.home (H.whereAt i) = r

theorem intact {r : P.Nodes} (hu : H.reuse S P r) (ha : P.available r) :
    ∃ i, i ∉ S ∧ Y.forest.set i = P.shape r ∧ Y.forest.selected i = true := by
  obtain ⟨i,hi,rfl⟩ := hu
  obtain ⟨_,hn,he⟩ := unused hi
  exact ⟨_,hn,he,(P.marked.keep P.legal (fun _ => true) _ he
    (by simp [Plan.select,show P.plan.available _ from ha])).1⟩

theorem affected {r : P.Nodes} {i : O.nodes} {j : Fin m}
    (H : Tracks O Y) (ho : O.forest.set i j = true) (hr : P.shape r j = true) :
    P.home (H.whereAt i) = r := by
  exact (P.legal.carries (0 : Right m ℚ) (fun _ => false)).new.unique
    (P.legal.keeps _ _ (H.carry.move _ _ ho)) hr

theorem allowed {r : P.Nodes} {i : O.nodes} {j : Fin m}
    (H : Tracks O Y) (h : P.Loyal) (ha : P.available r)
    (ho : O.forest.set i j = true) (hr : P.shape r j = true) :
    (O.stamp i).locked = false := by
  have he := H.affected ho hr
  subst r
  by_contra! hh
  exact ha.1 ⟨H.whereAt i,h _ (H.locked i (by simpa using hh)),P.legal.home_mem _⟩

end Tracks
end Rank2.Forest
