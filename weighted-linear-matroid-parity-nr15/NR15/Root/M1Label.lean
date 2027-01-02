import NR15.Root.M1Index

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

open DNS DNS.Spine
variable {addr : Address} {h : Fin n → Fin n} {K : Matrix (Fin n) (Fin n) F}
  {f : Fin n → F} {s : Stars K h} {E' : (hubs s f).Resolution} {g' : Guide E'}
  {J : Hub h}

def blockAt (a : Address) (v : MapData F) (k : ℕ) :=
  sheets a v (heads a v) (normalized a v) k

theorem stored (w : Index addr n) (z : Shows (x,u) g') (p : InputOK (hubs s f) x)
    (k : Hub h) : Spells (place addr) (piece E' k (g'.pin k)) (blockAt addr (x,u) (key g' k)) := by
  have m := at_pin w z k
  have b : (heads addr (x,u) (key g' k)).1 > 0 := by
    rw [m.2]
    exact card_pos.mpr ⟨_,mem_image_of_mem _ (Path.inside_scope E' k)⟩
  obtain ⟨i,v,y⟩ := mem_image.mp (m.get b)
  have a := Path.mem_scope.mp v
  have w₁ : wideAt (x,u) i.val = true ↔ E'.full k := (z.full _).trans (E'.same a).symm
  unfold piece
  split
  next t =>
    refine ⟨m,?_,?_,fun j q => normalized_here w z t q⟩
    · change wideAt _ (addr.2 _) = _
      rw [← y,w.2]; exact w₁.mpr t
    change (if wideAt _ (addr.2 _) then _ else _) = _
    rw [← y,w.2,ite_eq_left (w₁.mpr t)]
    rfl
  next t =>
    have eq := E'.singleton a t
    refine ⟨m,?_,?_⟩
    · change wideAt _ (addr.2 _) = _
      rw [← y,w.2]
      exact Bool.eq_false_iff.mpr (mt w₁.mp t)
    change (if wideAt _ (addr.2 _) then _ else _) = _
    rw [← y,w.2,ite_eq_right (mt w₁.mp t),p.hub,← eq]
    rfl

theorem printed (w : Index addr n) (z : Shows (x,u) g') (p : InputOK (hubs s f) x)
    (L : List (Hub h))
    (b : order (x,u) = Flow.Stack.repr 0 (L.map (key g')).reverse) :
    Print (place addr) (L.map (fun k => piece E' k (g'.pin k)))
      (display addr (x,u)).1 := by
  have q : PackedList (order (x,u)) (L.map (key g')) := b.symm ▸ packed_repr _
  have t : (order (x,u)).1 = L.length := q.1.trans (List.length_map _)
  refine ⟨by rw [List.length_map]; exact t,?_⟩
  intro i b
  rw [List.length_map] at b
  have h := q.2 i (by rw [List.length_map]; exact b)
  rw [List.getElem_map] at h
  rw [List.getElem_map]
  unfold display render
  simp only [tab_in _ _ (t.symm ▸ b : i < (order (x,u)).1),h]
  exact stored w z p _

end M1
end NR15.Root.Flag
