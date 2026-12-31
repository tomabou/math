import NR53.InitLabPeriodJoined

/-! Raw support can be transported independently on each named part. Both grade and raw exterior value are preserved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin
variable {F : Type} [Field F] {n : ℕ}
  {p s q : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L : Set (Fin n)}
  {B C : Plate F n} {P Q : FamilyOut F (Fin n)}
  {a t : ℕ} {x y : Ext F (Fin n → F)} {w b : ℤ}
  {H : Type} {U V : H → FamilyOut F (Fin n)} {S : Set H}

theorem transfer_join (m : Join U S w b x y)
    (f : ∀ i ∈ S, Parallel (U i) (V i)) :
    Wedge.Raw (Join V S) w x := by
  induction m with
  | empty S => exact ⟨_,_,.empty _⟩
  | @take S j w b u d x y z t hj g _ ih =>
    obtain ⟨_,_,a⟩ := (f _ hj w x).mp ⟨_,_,g⟩
    obtain ⟨_,_,c⟩ := ih (fun i e => f i e.1)
    exact ⟨_,_,.take hj a c⟩

theorem parallel_join (f : ∀ i ∈ S, Parallel (U i) (V i)) :
    Parallel (Join U S) (Join V S) := by
  intro w x
  constructor
  · rintro ⟨_,_,t⟩
    exact transfer_join t f
  · rintro ⟨_,_,t⟩
    exact transfer_join t (fun i e w x => (f i e w x).symm)

/-! Two readings of one pile agree on the stored pins and on all entries used by its contraction and lift. -/
theorem same_pin (m : B.Points h L) (v : C.Points h L) (e : i ∈ L) :
    B.pin i = C.pin i := Fin.ext ((m.head i e).symm.trans (v.head i e))

theorem same_centers (m : B.Points h L) (v : C.Points h L) :
    centers B.pin L = centers C.pin L := by
  ext i
  exact and_congr_right fun e => by rw [same_pin m v e]

theorem same_cell (m : B.Points h L) (v : C.Points h L)
    (u : B.Inside s j L P) (z : C.Inside s j L Q)
    (e : k ∈ centers B.pin L) : B.cell k = C.cell k := by
  have a := (same_centers m v).le e
  ext i
  exact ⟨fun b => (same_pin m v (u.subset k e b)).symm.trans b,
    fun b => (same_pin m v (z.subset k a b)).trans b⟩

theorem same_expose (m : B.Points h L) (v : C.Points h L)
    (a : OnAxes L x) : B.expose j x = C.expose j x := by
  rw [Plate.expose,Plate.expose,a.form_eq (A:=matrixForm B.alt) (B:=matrixForm C.alt)
    (fun i e k l => by rw [matrix_at,matrix_at,← m.entry i e k l,← v.entry i e k l])]
  exact Phys.Reader.push_agrees (a.contract _) (fun i e => by
    rw [Plate.axis_at,Plate.axis_at,← m.coeff _ e,← v.coeff _ e])

/-! The parent relation only sees the child values on its own coordinates. Unevaluated parts of the stored matrices play no role. -/
theorem same_parent (m : B.Points h L) (v : C.Points h L)
    (u : B.Inside s j L P) (z : C.Inside s j L Q)
    (f : Subtrees B s L B.old B.parts)
    (y : ∀ k ∈ centers B.pin L, Parallel (B.parts k) (C.parts k)) :
    Parallel P Q := by
  classical
  intro w x
  rw [u.raw,z.raw,← same_centers m v]
  apply exists_congr
  intro b
  rw [← parallel_join y w b]
  apply and_congr_right
  rintro ⟨_,_,r⟩
  rw [same_expose (j:=j) m v (f.located u r)]

theorem previous_price
    (y : ∀ i ∈ L, p i = stretch B.price j a i)
    (z : ∀ i ∈ L, p i = stretch C.price j a i) (e : i ∈ L) :
    C.price i = B.price i := by
  have t := (z _ e).symm.trans (y _ e)
  unfold stretch at t
  split at t <;> omega

theorem previous_shelf (m : B.Points h L) (v : C.Points h L)
    (u : B.Inside s j L P) (z : C.Inside s j L Q)
    (g : Subtrees C s L C.old C.parts)
    (y : ∀ i ∈ L, p i = stretch B.price j a i)
    (t : ∀ i ∈ L, p i = stretch C.price j a i)
    (e : k ∈ centers B.pin L) : Shelf s B.price B.old k (B.cell k) (C.parts k) := by
  have l := z.subset _ ((same_centers m v).le e)
  rw [same_cell m v u z e]
  apply (g k ((same_centers m v).le e)).move
  · exact fun i b => previous_price y t (l b)
  · intro i b
    have d := l b
    have p := m.from_old _ d
    exact (v.from_old _ d).trans ⟨p.len.symm,p.height.symm,
      fun i h => (p.cells i (h.trans_eq p.height.symm)).symm⟩

/-! Uniqueness of the raw support of a physical shelf, including records obtained by an independent reconstruction. -/
theorem shelf_parallel (f : Shelf s p h j L P) (g : Shelf s p h j L Q) :
    Parallel P Q := by
  induction f generalizing Q with
  | @flat p h j L P e _ z a =>
    cases g with
    | flat _ _ _ b => rw [a,b]; exact fun _ _ => Iff.rfl
    | high _ _ v t =>
      exact (v.ne ((z _ e).symm.trans (t _ e))).elim
  | @high p h j L P B a e _ r len y m u below _ _ ih =>
    cases g with
    | flat _ _ z _ => exact (r.ne ((z _ e).symm.trans (len _ e))).elim
    | @high _ _ _ _ _ C b _ _ _ len' t v l g _ _ =>
      have c : a = b := (len j e).symm.trans (len' j e)
      subst b
      exact same_parent m v u l below fun k e =>
        ih k e (previous_shelf m v u l g y t e)

end NR53.Branched.Rescan.Period
