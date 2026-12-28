import GMP.Panels.RawGroups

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

open Face.Stair Sum
open scoped Classical

theorem zone_part (hi : i < h.family.size) (Q : UMP.Selection m) :
    h.zone i (Q ∩ h.pairs i) = h.zone i Q := by
  ext x
  rw [zone,zone,mem_inter,mem_inter]
  apply and_congr_right
  intro mx
  rcases h.census hi mx with ⟨p,b,rfl⟩|a
  · rw [h.surface_real,h.surface_real,mem_inter,and_iff_left ((h.endpoint hi p b).mpr mx)]
  exact iff_of_true (h.surface_dummy a) (h.surface_dummy a)

theorem projected_part (J : h.Peak) (Q : UMP.Selection m) :
    h.projected J.val (part h.group Q (inl J)) = h.projected J.val Q := by
  rw [h.peak_part]
  funext z
  simp only [projected,weight,h.zone_part (h.peak J).1.1,target,inter_assoc,inter_self]
  rfl

noncomputable def lengths (Q : UMP.Selection m) := Face.Stair.size h.group Q

theorem peak_length (J : h.Peak) : h.lengths Q (.inl J) = (Q ∩ h.pairs J.val).card := by
  rw [lengths,Face.Stair.size,h.peak_part]

theorem peak_used (J : h.Peak) : 0 < h.lengths Q (.inl J) ↔ h.used Q J.val := by
  rw [h.peak_length,h.used_iff,card_pos]

theorem loose_length (p : h.Loose) : h.lengths Q (.inr p) = if p.val ∈ Q then 1 else 0 := by
  rw [lengths,Face.Stair.size,h.loose_part]
  by_cases m : p.val ∈ Q
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr m)]; simp [m]
  · have e : Q ∩ {p.val} = ∅ := by ext x; simp; exact fun a b => m (b ▸ a)
    simp [e,m]

theorem loose_used (p : h.Loose) : 0 < h.lengths Q (.inr p) ↔ p.val ∈ Q := by
  rw [h.loose_length]
  split <;> simp_all only [Nat.lt_one_iff,Nat.lt_irrefl,iff_self]

abbrev Port (Q : UMP.Selection m) (D : Finset (Fin n)) :=
  Dormant.Live (h.lengths Q) ⊕ Dormant.Live (h.lengths Q) ⊕ ↥D

def first (u : h.Group) : Node n m :=
  match u with
  | .inl J => h.bud J.val
  | .inr p => .inl (p.val,false)

noncomputable def last (u : h.Group) (Q : UMP.Selection m) : Node n m → Bit :=
  match u with
  | .inl J => h.projected J.val Q
  | .inr p => atom (.inl (p.val,true))

noncomputable def row (Q : UMP.Selection m) (D : Finset (Fin n)) :
    h.Port Q D → Node n m → Bit
  | .inl j => atom (h.first j.val)
  | .inr (.inl j) => h.last j.val Q
  | .inr (.inr z) => atom (unitRow m (2*m+n) z.val)

def scope (Q : UMP.Selection m) (D : Finset (Fin n)) : h.Port Q D → Finset (Node n m)
  | .inl j => {h.first j.val}
  | .inr (.inl ⟨.inl J,_⟩) => h.zone J.val Q
  | .inr (.inl ⟨.inr p,_⟩) => {.inl (p.val,true)}
  | .inr (.inr z) => {unitRow m (2*m+n) z.val}

def variablePort (Q : UMP.Selection m) (D : Finset (Fin n)) : h.Port Q D → Prop
  | .inr (.inl ⟨.inl _,_⟩) => True
  | _ => False

end GMP.Panels.FrozenChart
