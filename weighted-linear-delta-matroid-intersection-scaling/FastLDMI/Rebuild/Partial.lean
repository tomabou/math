import FastLDMI.Rebuild.Hub

/-!
# Compatibility on the quotient

During the upward pass one may leave an alternating correction
undetermined. A single correction works simultaneously at both
ends of the new positive branch.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {P : Rep V K} {A B N : Change V K} {L M : Matrix V V K}
  {q r s : V → ℤ} {J : Finset V} {i h k : V} {l : ℤ}

def Sends (A : Change V K) (P : Rep V K) :=
  Same (A * P) (graph ∅ 0)

def ModSlide (q r : V → ℤ) (A : Change V K) :=
  ∃ Z : Matrix V V K, Alt Z ∧ Preserves q r (slide Z * A)

def ModAlong (q : V → ℤ) (k : V) (r : V → ℤ) (h : V) (l : ℤ) (A : Change V K) :=
  ∃ Z : Matrix V V K, Alt Z ∧ Along q k r h l (slide Z * A)

theorem ModAlong.base (e : ModAlong q k r h l A) : ModSlide q r A := by
  obtain ⟨Z,a,w⟩ := e
  exact ⟨_,a,w.base⟩

theorem ModAlong.high (e : ModAlong q k r h l A) :
    ModSlide (grow q k l) (grow r h l) A := by
  obtain ⟨Z,a,w⟩ := e
  exact ⟨_,a,w.high⟩

namespace ModSlide

theorem of_preserves (u : Preserves q r A) : ModSlide q r A := by
  exact ⟨0,by constructor <;> intros <;> simp,by rw [slide_zero,Matrix.one_mul]; exact u⟩

theorem iso (w : ModSlide q r A) : Iso A := by
  obtain ⟨Z,a,e⟩ := w
  have x := (slide_iso a).inv.mul e.toIso
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ (slide_iso a).unit,Matrix.one_mul] at x

theorem right (w : ModSlide q r A) (e : Preserves r s B) :
    ModSlide q s (A*B) := by
  obtain ⟨Z,a,t⟩ := w
  exact ⟨Z,a,by rw [← Matrix.mul_assoc]; exact t.mul e⟩

theorem left (w : ModSlide q r A) (e : Compatible s q L) :
    ModSlide s r (basis L * A) := by
  obtain ⟨Z,a,t⟩ := w
  have x := e.preserves.mul t
  rw [← Matrix.mul_assoc,basis_slide e.unit,Matrix.mul_assoc] at x
  refine ⟨_,Star.alt_of_quad ?_,x⟩
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

theorem slide (w : ModSlide q r A) (e : Alt M) :
    ModSlide q r (Polar.slide M * A) := by
  obtain ⟨Z,a,t⟩ := w
  refine ⟨Z - M,Star.alt_of_quad (fun x => by
    rw [sub_mulVec,dotProduct_sub,Star.alternating a,Star.alternating e,sub_zero]),?_⟩
  rw [← Matrix.mul_assoc,slide_mul,sub_add_cancel]; exact t

end ModSlide

theorem vertical_iff (x : H V → K) :
    On (graph ∅ 0) x ↔ pos x = 0 := by rw [graph_on,zero_mulVec,pos_eq]

theorem Sends.vanish (t : Sends A P) (v : H V → K) (e : On P v) :
    pos (A *ᵥ v) = 0 := (vertical_iff _).mp ((Same.on_iff t _).mp (e.map A))

theorem Sends.back (t : Sends A P) (a : Iso A) (x : H V → K) (z : pos x = 0) :
    On P (A⁻¹ *ᵥ x) := by
  have y := ((Same.on_iff t x).mpr ((vertical_iff x).mpr z)).map A⁻¹
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ a.unit,Matrix.one_mul] at y

theorem Sends.vertical (n : Sends N P) (a : Iso A) (u : Sends A P) :
    Vertical (N*A⁻¹) := by
  intro x z; rw [← mulVec_mulVec]; exact n.vanish _ (u.back a _ z)

theorem Sends.congr (n : Sends N P) (u : Projects B M) (e : Iso B) : Sends (B*N) P := by
  have s := (Same.map n B)
  have y : Same (B * graph ∅ 0) (graph ∅ 0) := by
    apply Same.symm
    apply Same.eq_of_on (e.map (coord_plane _)) (coord_plane _)
    rintro _ ⟨v,rfl⟩
    rw [vertical_iff,← mulVec_mulVec]
    exact u.vertical _ ((vertical_iff _).mp ⟨v,rfl⟩)
  unfold Sends; rw [Matrix.mul_assoc]; exact s.trans y

theorem Sends.quotient (n : Sends N P) (u : Sends A P)
    (m : ModSlide q r A) (b : Preserves s r N) : Compatible s q (zBlock (N*A⁻¹)) := by
  have c := (n.vertical m.iso u).projects
  obtain ⟨Z,_,w⟩ := m
  have x := b.mul w.inv
  rw [Matrix.mul_inv_rev,slide_inv,← Matrix.mul_assoc] at x
  exact (c.slide_right _).compatible x

theorem ModAlong.of_projection (n : Along s i r h l N) (a : Iso A)
    (p : Projects (N*A⁻¹) M) (e : Compatible s q M)
    (y : Compatible (grow s i l) (grow q k l) M) :
    ModAlong q k r h l A := by
  have z : Along q k r h l (basis M⁻¹ * N) :=
    ⟨e.inv.preserves.mul n.base,y.inv.preserves.mul n.high⟩
  have f (v) : pos ((basis M⁻¹ * N) *ᵥ v) = pos (A *ᵥ v) := by
    have t := p (A *ᵥ v)
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ a.unit,Matrix.mul_one] at t
    rw [← mulVec_mulVec,projects_basis _ _,t,mulVec_mulVec,nonsing_inv_mul _ e.unit,
      one_mulVec]
  obtain ⟨Z,alt,g⟩ := iso_cover z.base.toIso a f
  exact ⟨_,alt,g ▸ z⟩

theorem ModSlide.hub (n : Along s i r h l N) (w : 0 ≤ l) (d : Sends N P)
    (m : ModSlide q r A) (u : Sends A P)
    (b : Pivots q (zBlock (N*A⁻¹) i) k) :
    ModAlong q k r h l (basis (fan k (divided k (zBlock (N*A⁻¹) i))) * A) := by
  have g := d.quotient u m n.base
  have y := b.ready.compatible
  have a := y.preserves.toIso.mul m.iso
  apply ModAlong.of_projection n a _ (g.mul y.inv) (g.fan_lift w b)
  rw [Matrix.mul_inv_rev,basis_inv y.unit,← Matrix.mul_assoc]
  exact (d.vertical m.iso u).projects.mul (projects_basis _)

end
end FastLDMI.Polar
