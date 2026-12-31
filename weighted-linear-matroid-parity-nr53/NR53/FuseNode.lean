import NR53.PushTime

/-! A motion with no merge, change of pivot, or nonzero coefficient
only increases the existing length. At a leaf the length remains zero. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}

section

def longer (a t : ℕ) := if a = 0 then 0 else a+t

theorem Shelf.extend {Q : FamilyOut F (Fin n)} (m : Shelf s p h j L Q)
    (e : ∀ i ∈ L, r i = stretch p j (t:ℤ) i)
    (y : ∀ i ∈ L, h' i = Pile.resize (h i) (longer (h i).1 t)) :
    Shelf s r h' j L Q := by
  cases m with
  | flat v u z q =>
    refine .flat v u (fun i w => by rw [y i w,Pile.resize,z i w];simp [longer]) (q.trans ?_)
    apply leaf_eq
    intro i w n
    rw [e i w,e _ v,stretch,stretch,ite_eq_right (Ne.symm n),ite_eq_left rfl]
    omega
  | @high _ _ _ _ _ d a v u l z q m f w x k =>
    refine .high v u (show 0 < a+t by omega) ?_ ?_
      (m.change (fun i b => Or.inl (by rw [y i b];rfl))) f w x k
    · intro i b
      simp only [y i b,Pile.resize,z i b,longer,ite_eq_right l.ne']
    · intro i b
      rw [e _ b,stretch,q i b,stretch,stretch]
      split <;> omega

theorem Rim.replace {Q : FamilyOut F (Fin n)} {a : Prop} (m : Rim s p h j L Q a)
    (y : ∀ i ∈ L, h' i = h i) : Rim s p h' j L Q a := by
  have w (i) (b : i ∈ L) : Pile.Same (h i) (h' i) := by rw [y _ b]; exact .refl _
  constructor
  · intro z
    obtain ⟨d,q⟩ := m.1 z
    exact ⟨d,q.held,q.points.change (fun i b => .inr (w _ b)),q.info,q.price,q.lower,q.real⟩
  · intro z
    exact (m.2 z).move (fun _ _ => rfl) w

namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)

def Fused : Prop :=
  g.stage.level b.val = 2 ∧ ∀ i, g.toHead i = b → Wedge.home R i = b.val ∧ g.coeff i = 0

def keep (P : H → FamilyOut F (Fin n)) : FamilyOut F (Fin n) :=
  if Fused g b then P (R.ofAxis b.val) else held g b v P

def record (x : Data F) (h : Fin n → Pile F) (t : ℕ) (i : Fin n) :=
  if Fused g (g.toHead i) then Pile.resize (h i) (longer (h i).1 t)
  else update g x h t i

theorem shared (q : Fused g b) (i) :
    R.ofAxis i = R.ofAxis b.val ↔ g.toHead i = b := by
  refine ⟨fun a => Subtype.ext ((g.together a).trans b.property),fun a => ?_⟩
  simpa only [Wedge.home,R.own] using congrArg R.ofAxis (q.2 i a).1

theorem fiber (q : Fused g b) :
    {k | g.boss k = b} = {R.ofAxis b.val} := by
  ext k
  change g.toHead (R.hub k) = b ↔ k = R.ofAxis b.val
  rw [← shared g b q,R.own]

end Save

end

/-! The short physical representation agrees with the full
contraction on raw terms and supports the same future openings. -/
namespace Save
variable (g : Guide E) (b : g.Heads) (v : Alt B)
  (m : Loaded R s p h P) (o : ∀ i, s i % 2 = 1)
  (u : Wedge.Compatible p s (matrixForm v) (matrixForm D.form))
  (d : ∃ z : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = z)
  (f : E.full (R.ofAxis b.val)) (clean : NoInside R B)

theorem plain (q : Fused g b) (m : Shape R p s P) (clean : NoInside R B)
    (w x) (a : Raw (P (R.ofAxis b.val)) w x) : g.contract v x = x := by
  obtain ⟨_,_,z⟩ := a
  have l := m.place _ z
  have y : OnAxes {i | g.toHead i = b} x := by rw [← Set.ext (shared g b q)]; exact l
  rw [g.local_contract v _ y,no_contact l (A := matrixForm v) (fun i a j u => by
    rw [matrix_at]; exact clean i j (Eq.trans a (Eq.symm u)))]
  apply y.fixed
  intro i a
  rw [Guide.entry,(q.2 i a).2,zero_smul,add_zero]

theorem kept (m : Shape R p s P) (clean : NoInside R B) :
    Related (grouped P g.boss b) (keep g b v P) (g.contract v) := by
  unfold keep
  split
  next q =>
    rw [grouped,fiber g b q,only_one (m.real _).empty]
    intro w x
    constructor
    · exact fun a => ⟨_,a,plain g b v q m clean _ _ a⟩
    · rintro ⟨_,a,rfl⟩; rwa [plain g b v q m clean _ _ a]
  · exact related g b v m clean

include m clean o in
theorem kept_fees (c z : Fin n → F) :
    Costs (Join (fun b => keep g b v P) Set.univ) (matrixForm (g.outside_alt v))
      (g.pullRow c) (g.pullRow z) = Costs (Join P Set.univ) (matrixForm v) c z :=
  g.costs v c z (m.shape o).place ((m.shape o).central o)
    (fun b => kept g b v (m.shape o) clean)

include m o u d clean in
theorem kept_rim (x : Data F) (data : ∀ i k : Fin n, edge x i.val k.val = B i k)
    (pos : 0 < t) (limit : g.stage.level b.val = 1 → 0 < (h b.val).1 → t ≤ (h b.val).1) :
    Rim s (g.advance p t) (record g x h t) b.val {i | g.toHead i = b}
      (keep g b v P) (expires g b h t) := by
  unfold keep
  split
  next q =>
    have l := m (R.ofAxis b.val)
    rw [show R.hub (R.ofAxis b.val) = b.val from (q.2 _ (g.held b)).1,
      Set.ext (shared g b q)] at l
    refine ⟨fun a => (show False from by have := a.1; have := q.1;omega).elim,
      fun _ => l.extend (t := t) ?_ ?_⟩
    · exact fun i a => (g.growing b ((g.hot _).mp q.1) p t i a).symm
    · intro i a
      rw [record,show g.toHead i = b from a,ite_eq_left q]
  next q =>
    apply (rim g b v m o u d clean x data pos limit).replace
    intro i a
    rw [record,show g.toHead i = b from a,ite_eq_right q]

end Save

end NR53.Front
