import NR53.Settlement

/-! Child labels partition the parent. Reading a real frame
strictly decreases the sum of the stored heights. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {d : Plate F n} {P : FamilyOut F (Fin n)}
  {K : Matrix (Fin n) (Fin n) F}
variable {t : ℕ}
namespace Branch
open PlateUse
variable (z : Branch s p h a j d P t)

section

include z

omit z in
theorem down (e : a i = j) : pin a j d i = d.pin i := by
  simp only [pin,replacePart,ite_eq_left e]

theorem parent (i) (e : ∀ i, a (a i) = a i) : a (pin a j d i) = a i := by
  by_cases w : a i = j
  · rw [down (d := d) w,w]; exact (z.info.child _ w).1
  simp [pin,replacePart,w,e]

theorem fixed_down (e : ∀ i, a (a i) = a i) (i) :
    pin a j d (pin a j d i) = pin a j d i := by
  by_cases w : a i = j
  · obtain ⟨b,u⟩ := z.info.child i w
    rw [down (d := d) w,down (d := d) b,u]
  simp [pin,replacePart,w,e]

theorem cell (e : ∀ i, a (a i) = a i) (k : Fin n) (v : a k = j) (w : pin a j d k = k) :
    {i | pin a j d i = k} = d.cell k := by
  ext i
  change pin a j d i = k ↔ d.pin i = k
  have g : k ∈ centers d.pin {l | a l = j} := ⟨v,(down (d := d) v).symm.trans w⟩
  constructor
  · intro y
    have b : a i = j := (z.parent i e).symm.trans ((congrArg a y).trans v)
    exact (down (d := d) b).symm.trans y
  intro y
  exact (down (d := d) (z.info.subset k g y)).trans y

theorem other (e : ∀ i, a (a i) = a i) (k : Fin n) (v : a k = k) (w : k ≠ j) (i) :
    pin a j d i = k ↔ a i = k := by
  constructor
  · intro y
    exact (z.parent i e).symm.trans ((congrArg a y).trans v)
  intro y
  simp [pin,replacePart,y,w]

omit z in
theorem prev (i : Fin n) (v : a i = j) : previous a j d h i = d.old i := by
  simp [previous,replacePart,v]

theorem drop (i : Fin n) (v : a i = j) :
    (previous a j d h i).2.1 < (h i).2.1 := by
  rw [prev (d := d) i v,(z.points.from_old i v).height]
  exact Nat.sub_lt (z.points.exists_at i v) (by decide)

theorem less : mass (previous a j d h) < mass h := by
  unfold mass
  apply sum_lt_sum _ ⟨j,mem_univ j,z.drop j z.fixed⟩
  intro i _
  by_cases v : a i = j
  · exact (z.drop i v).le
  simp [previous,replacePart,v]

end

/-! The total price read at the leaves is independent of
whether we unroll a positive branch before the read. -/
section

include z

theorem unchanged :
    startPrices (previous a j d h) (pin a j d) (earlier a j d p) = startPrices h a p := by
  funext i
  by_cases y : a i = j
  · simp only [startPrices,previous,pin,earlier,replacePart,y,↓reduceIte]
    rw [original_eq i _ _ (z.points.from_old i y),
      original_pop i j (d.pin i) (p i) (z.points.exists_at i y) (z.points.head i y),z.len _ y,z.price _ y]
    have e : stretch d.price j (t:ℤ) i + adjust i.val j.val t = d.price i := by
      by_cases e : i = j
      · simp [e,stretch,adjust]
      simp [stretch,adjust,show i.val ≠ j.val from fun v => e (Fin.ext v),Ne.symm e]
    rw [e]
  simp [startPrices,previous,pin,earlier,replacePart,y]

theorem valid_down (g : ∀ i, TrueDepth (h i)) (i) : TrueDepth (previous a j d h i) := by
  by_cases y : a i = j
  · have q := z.points.from_old i y
    rw [prev i y]
    exact ((g i).below.pop (z.points.exists_at _ y)).same
      ⟨q.len.symm,q.height.symm,fun k b => (q.cells _ (by rwa [q.height])).symm⟩
  simpa [previous,replacePart,y] using g i

theorem shelf_down (e : ∀ i, a (a i) = a i)
    (q : ∀ k, a k = k → ∃ P, Shelf s p h k {i | a i = k} P)
    (k : Fin n) (v : pin a j d k = k) :
    ∃ P, Shelf s (earlier a j d p) (previous a j d h) k {i | pin a j d i = k} P := by
  by_cases l : a k = j
  · have b : k ∈ centers d.pin {i | a i = j} := ⟨l,(down (d := d) l).symm.trans v⟩
    rw [z.cell e _ l v]
    refine ⟨_,(z.lower k b).move ?_ ?_⟩
    · intro i u
      have f : a i = j := z.info.subset _ b u
      simp [earlier,replacePart,f]
    · intro i u
      rw [prev i (z.info.subset _ b u)]
      exact Pile.Same.refl _
  have r : a k = k := by simpa [pin,replacePart,l] using v
  have ne : k ≠ j := fun w => l (r.trans w)
  obtain ⟨P,m⟩ := q _ r
  rw [Set.ext (z.other e k r ne)]
  refine ⟨P,m.move ?_ ?_⟩
  · intro i v; change a i = k at v
    simp [earlier,replacePart,v,ne]
  · intro i v; change a i = k at v
    simp only [previous,replacePart,v,ite_eq_right ne]
    exact Pile.Same.refl _

end

end Branch

end NR53.Phys
