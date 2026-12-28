import GMP.Trail.Terminal

/-!
# Restricting the telescope to an initial segment

Only the initial and first excluded units survive the cancellations.
The absent unit has name zero and contributes zero at every coordinate.
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

def unitOf (r : ℕ) (u : Node n m) : Bit := if r = num u then 1 else 0

@[simp] theorem unitOf_zero (u : Node n m) : unitOf 0 u = 0 :=
  ite_eq_right (positive u).ne

@[simp] theorem unitOf_name (i u : Node n m) : unitOf (num i) u = atom i u := by
  simp [unitOf,atom,Names.injective.eq_iff]

namespace Walk

theorem prefix_sum {p : Node n m → Physical.Code (Node n m)} {P : Node n m → Prop}
    [DecidablePred P] (walk : Walk p i l) (closed : Initial p P) :
    ∃ a b, l = a ++ b ∧ (∀ z ∈ a, P z.2) ∧ (∀ z ∈ b, ¬P z.2) ∧
      ∀ u, ((l.map Prod.snd).map fun x => if P x then glyph (p x) u else 0).sum =
        atom i u + unitOf (front (ids b)) u := by
  induction walk with
  | @last i x code =>
    by_cases e : P x
    · refine ⟨[(i,x)],[],rfl,by simp [e],by simp,?_⟩
      simp [e,code,glyph,atom,front,ids]
    refine ⟨[],[(i,x)],rfl,by simp,by simp [e],?_⟩
    simp [e,front,ids,CharTwo.add_self_eq_zero]
  | @step i j x code l t ih =>
    by_cases e : P x
    · obtain ⟨a,b,rfl,h1,h2,sum⟩ := ih
      refine ⟨(i,x)::a,b,rfl,?_,h2,?_⟩
      · intro z m
        rcases List.mem_cons.mp m with rfl|m
        · exact e
        exact h1 _ m
      intro u
      rw [List.map_cons,List.map_cons,List.sum_cons,ite_eq_left e,sum,code]
      change glyph (Physical.both (Physical.unit i) (Physical.unit j)) u + _ = _
      rw [glyph_both,add_assoc,← add_assoc (atom j u),CharTwo.add_self_eq_zero,zero_add]
    have none (y) (m : y ∈ l.map Prod.snd) : ¬P y :=
      fun b => e (t.prior closed (congrArg Prod.snd code) m b)
    refine ⟨[],(i,x)::l,rfl,by simp,?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact e
      exact none _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    intro u
    simp only [List.map_cons,List.sum_cons,ite_eq_right e,zero_add]
    rw [show front (ids ((i,x)::l)) = num i from rfl,unitOf_name,CharTwo.add_self_eq_zero]
    apply List.sum_eq_zero
    intro z m
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    exact ite_eq_right (none y mem)

end Walk
end GMP.Trail
