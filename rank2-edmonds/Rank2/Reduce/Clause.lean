import Rank2.Reduce.Real

/-! Real equations carry the original variable indices and signs. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}
variable {H : Flat q K} {r' : Line q} {σ : Type} {g : Gauge K} {h : ℕ}

def peer (s : Layout m q) (L : Route q) (a : s.Pin) : T :=
  let r := L.root (s.index a)
  if s.index a ∈ L.live then
    match s.slot r.1 with
    | some j => (j,r.2)
    | none => a.val
  else a.val

def link (s : Layout m q) (L : Route q) (a : s.Pin) : Ends m :=
  ⟨a.val,s.peer L a,decide (s.index a ∈ L.live)⟩

def weight (s : Layout m q) (H : Flat q K) (a : s.Pin) : K := H.wt (s.index a)

def rule (s : Layout m q) (H : Flat q K) (a : s.Pin) : Eqn m K :=
  (s.link H.toRoute a).eqn (s.weight H a)

theorem link_ok (s : Layout m q) (hH : H.Valid) (a : s.Pin) :
    (s.link H.toRoute a).link = true ↔ s.weight H a ≠ 0 := by
  simp [link,weight,hH.nz]

theorem peer_index {a b : s.Pin} (ha : s.index a ∈ H.live)
    (hb : s.index b = H.root (s.index a)) :
    s.peer H.toRoute a = b.val := by
  simp only [peer,ha,ite_true,← hb,index_eq]
  rfl

theorem Reported.row_eq (hH : Reported s B D H) (a : s.Pin) (v : T → K) :
    (s.rule H a).Holds v ↔ s.slice v (s.index a) =
      H.wt (s.index a) * s.slice v (H.root (s.index a)) := by
  rw [slice_index]
  change v a.val = H.wt (s.index a) * v (s.peer H.toRoute a) ↔ _
  by_cases ha : s.index a ∈ H.live
  · obtain ⟨b,hb⟩ := hH.pin_root a ha
    rw [peer_index ha hb,← hb,slice_index]
  · simp [hH.valid.dead ha]

theorem Reported.rules (hH : Reported s B D H) (v : T → K) :
    (∀ a, (s.rule H a).Holds v) ↔ Clip B D s.area v := by
  rw [s.clip,← hH.exact]
  constructor
  · intro hv r
    cases hr : s.slot r.1 with
    | some i =>
      obtain ⟨a,rfl⟩ := pin_of_real hr
      exact (hH.row_eq _ _).mp (hv a)
    | none =>
      obtain ⟨h₁,h₂⟩ := hH.lonely hr
      rw [h₁,h₂,one_mul]
  · exact fun hv a => (hH.row_eq _ _).mpr (hv _)

def fill (s : Layout m q) (v : Line q → K) (r : T) : K :=
  if h : r.1 ∈ s.area then v (s.index ⟨r,h⟩) else 0

theorem fill_at (s : Layout m q) (v : Line q → K) (a : s.Pin) :
    s.fill v a.val = v (s.index a) := dite_eq_left a.property

theorem Reported.fill (hH : Reported s B D H) {u : Line q → K} (hu : H.In u) :
    Clip B D s.area (s.fill u) := by
  apply (hH.rules _).mp
  intro a
  change s.fill _ a.val = H.wt (s.index a) * s.fill _ (s.peer H.toRoute a)
  rw [fill_at]
  by_cases ha : s.index a ∈ H.live
  · obtain ⟨b,hb⟩ := hH.pin_root a ha
    rw [peer_index ha hb,fill_at,hb,←hu (s.index a)]
  · rw [hu (s.index a),hH.valid.dead ha,zero_mul,zero_mul]

end Layout
end Rank2.Local
