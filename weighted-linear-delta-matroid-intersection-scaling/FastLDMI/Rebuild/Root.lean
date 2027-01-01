import FastLDMI.Rebuild.Covector

/-!
# Changing the physical origin at a tight support
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B L M : Matrix V V K} {D J : Finset V} {h i k : V}
  {f z : V → K} {a c : K} {P : Rep V K} {x v : H V → K}
  {U T R : Change V K} {q r s : V → ℤ} {l : ℤ}

theorem turn_position (D : Finset V) (x : H V → K) :
    pos (turn K D *ᵥ x) = swapOn D (pos x) (mom x) := by
  ext i; by_cases d : i ∈ D <;> simp [turn_mv,changeAt,pos,mom,swapOn,d]

theorem turn_momentum (D : Finset V) (x : H V → K) :
    mom (turn K D *ᵥ x) = swapOn D (mom x) (pos x) := by
  ext i; by_cases d : i ∈ D <;> simp [turn_mv,changeAt,pos,mom,swapOn,d]

theorem pivot_horizontal (y : Pivot A D B) (x : H V → K)
    (p : mom x = A *ᵥ pos x) :
    mom (turn K D *ᵥ x) = B *ᵥ pos (turn K D *ᵥ x) := by
  rw [turn_position,turn_momentum,p]; exact (y _).symm

theorem screen_zero (e : IsUnit L.det) (x : H V → K) :
    mom (screen L A *ᵥ x) = 0 ↔ mom x = A *ᵥ pos x := by
  rw [screen_mom,← sub_eq_zero (a := mom x)]
  exact ⟨unit_iff.mp (by rw [det_transpose]; exact isUnit_nonsing_inv_det _ e) _,
    fun k => by rw [k,mulVec_zero]⟩

theorem screen_display (e : IsUnit L.det) (u : Alt A) : Displays (screen L A) A := by
  apply Same.symm
  apply Same.eq_of_on ((screen_iso e u).map ((graph_plane ..).mpr u)) (coord_plane _)
  rintro _ ⟨x,rfl⟩
  rw [graph_horizontal,zero_mulVec,← mulVec_mulVec,screen_zero e,← graph_horizontal]
  exact ⟨x,rfl⟩

theorem screens_horizontal (y : Pivot A D B) (u : Alt A) (e : IsUnit L.det)
    (g : IsUnit M.det) (r : R * screen L A = screen M B * turn K D) : Horizontal R := by
  intro x p
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((screen L A).isUnit_iff_isUnit_det.mpr (screen_iso e u).unit) x
  rw [mulVec_mulVec,r,← mulVec_mulVec,screen_zero g]
  exact pivot_horizontal y _ ((screen_zero e _).mp p)

theorem vertical_empty (t : Projects T M) (v : Iso T) :
    Same (T * graph ∅ 0) (graph ∅ 0) := by
  have s : Sends (1 : Change V K) (graph ∅ 0) := by
    unfold Sends; rw [Matrix.one_mul]
  have g := s.congr t v
  rw [Matrix.mul_one] at g; exact g

theorem sends_pivot (t : Projects T M) (v : Iso T) (e : R * U = T * turn K D) :
    Sends R (U * graph D 0) := by
  unfold Sends
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have a := turn_coord K D D
  rw [show D ∆ D = ∅ by simp] at a
  exact ((a.map T).symm).trans (vertical_empty t v)

namespace Table
variable {S W : Table V K}

def Attains (S : Table V K) (D : Finset V) :=
  S.legal D ∧ ∃ P, S.Exact D P

theorem Safe.attains (u : S.Safe) (j : S.legal D) (s : Shows (S.state D) ∅)
    (z : S.fee D = 0) : S.Attains D := by
  obtain ⟨P,k,_⟩ := (u.tight_empty j).mpr ⟨s,z⟩
  exact ⟨j,_,k⟩

theorem Attains.unact (b : (S.act U).Attains D) (w : Preserves S.q S.q U)
    (s : S.Safe) : S.Attains D := by
  obtain ⟨j,P,t⟩ := b
  obtain ⟨R,r,_⟩ := s.unact t w
  exact ⟨j,_,r⟩

theorem Attains.unrise (b : (S.rise h l).Attains D) (s : S.Ordinary)
    (u : 0 < l) : S.Attains D := by
  obtain ⟨j,_,e⟩ := b
  obtain ⟨R,_,r,_⟩ := s.down j u e
  exact ⟨j,_,r⟩

theorem Attains.child {I : Type} [Fintype I] [DecidableEq I] {g : V → I}
    {T : Tables g K} (e : (join g T).Attains D) (s : ∀ i, (T i).Safe) (i : I) :
    (T i).Attains (Bundle.cut g i D) := by
  obtain ⟨j,_,e⟩ := e
  obtain ⟨R,r,_⟩ := split_tight s j e
  exact ⟨j i,_,r i⟩

theorem Attains.chart (b : (S.rise h l).Attains D) (s : S.Ordinary) (u : 0 < l) :
    ∃ J i, Shows (S.state D) J ∧ Single h J i ∧
      Along (flipPrice S.q J) i S.q h l (straight (S.state D) J) := by
  obtain ⟨j,P,e⟩ := b
  rw [rise_exact] at e
  obtain ⟨J,d⟩ := e.plane.chart
  obtain ⟨a,y⟩ := (e.test _).mp d
  obtain ⟨i,x,t⟩ := simultaneous (s.plane _) (s.bound _ j) (s.even j) u a y
  exact ⟨J,i,a,x,t⟩

theorem pivot_down (p : S.Safe) (d : S.legal D) (y : Pivot A D B)
    (j : Reg A D) (z : S.fee D = 0)
    (u : Alt A) (w : Alt B) (e : IsUnit L.det) (g : IsUnit M.det)
    (s : S.map = screen L A)
    (r : R * S.map = screen M B * turn K D) (m : ModSlide q S.q R) :
    Preserves q S.q R := by
  have t := (screen_display e u).test (screen_iso e u) D
  rw [← s] at t
  have b : Peak (S.state D) S.q ∅ := by
    refine ⟨t.mpr j,?_⟩
    rw [score_eq,show cost S.q ∅ = 0 from sum_empty,← z]
    exact p.bound _ d
  have f := sends_pivot (screen_projects M B) (screen_iso g w) r
  rw [s] at r
  exact m.root (screens_horizontal y u e g r) f (p.plane _) b

end Table
end
end FastLDMI.Polar
