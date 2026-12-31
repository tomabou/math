import Rank2.Union.Flat

/-! One strict restriction substitutes the value at a single old root.
The remaining roots are unchanged. -/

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

def Route.move (R : Route m) (i j : T) (off : Bool) : Route m where
  root a := if R.root a = i then j else R.root a
  live := if off then R.live.filter (fun a => R.root a ≠ i) else R.live

namespace Flat
variable {H H' : Flat m K} {i j l : Line m} {off : Bool}

def move (H : Flat m K) (i j : T) (off : Bool) (d : K) : Flat m K where
  toRoute := H.toRoute.move i j off
  wt a := if H.root a = i then H.wt a * d else H.wt a

structure Step (H : Flat m K) (i j : T) (off : Bool) (d : K) : Prop where
  root : i ∈ H.toRoute.roots
  flag : off = true ↔ d = 0
  live : d ≠ 0 → j ∈ H.toRoute.roots ∧ i ≠ j

theorem unchanged (H : Flat m K) (i j : T) (off : Bool) (c : K) (hl : H.root l ≠ i) :
    (H.move i j off c).root l = H.root l ∧
    (H.move i j off c).wt l = H.wt l := by simp [move,Route.move,hl]

theorem Step.nz (h : H.Valid) (s : H.Step i j off c) (a : T) :
    (H.move i j off c).wt a ≠ 0 ↔ a ∈ (H.move i j off c).live := by
  by_cases he : H.root a = i
  · cases off with
    | false =>
      have hc : c ≠ 0 := fun ht => Bool.false_ne_true (s.flag.mpr ht)
      simp [move,Route.move,he,hc,h.nz]
    | true => simp [move,Route.move,he,s.flag.mp rfl]
  · cases off <;> simp [move,Route.move,he,h.nz]

theorem Step.good (h : H.Valid) (s : H.Step i j off c) (he : e ∈ (H.move i j off c).live) :
    (H.move i j off c).root e ∈ H.toRoute.roots ∧ (H.move i j off c).root e ≠ i := by
  by_cases hh : H.root e = i
  · have ht := (s.nz h _).mpr he
    simp only [move,hh,ite_true] at ht
    obtain ⟨hr,hn⟩ := s.live (mul_ne_zero_iff.mp ht).2
    simpa [move,Route.move,hh] using And.intro hr hn.symm
  · have ht := (s.nz h _).mpr he
    rw [(unchanged _ _ _ _ _ hh).2] at ht
    rw [(unchanged _ _ _ _ _ hh).1]
    exact ⟨h.anchor ((h.nz _).mp ht),hh⟩

theorem Step.fixed (h : H.Valid) (s : H.Step i j off c) (he : e ∈ (H.move i j off c).live) :
    (H.move i j off c).root ((H.move i j off c).root e) = (H.move i j off c).root e ∧
    (H.move i j off c).wt ((H.move i j off c).root e) = 1 := by
  obtain ⟨hr,hn⟩ := s.good h he
  obtain ⟨ha,hb⟩ := h.roots.mp hr
  obtain ⟨hx,hy⟩ := unchanged H i j off c (ha.symm ▸ hn)
  exact ⟨hx.trans ha,hy.trans hb⟩

theorem Step.valid (h : H.Valid) (s : H.Step i j off c) : (H.move i j off c).Valid :=
  ⟨s.nz h,fun _ he => (s.fixed h he).1,fun _ he => (s.fixed h he).2⟩

theorem Step.roots (h : H.Valid) (s : H.Step i j off c) :
    (H.move i j off c).toRoute.roots = H.toRoute.roots.erase i := by
  ext e
  rw [Finset.mem_erase]
  constructor
  · intro he
    obtain ⟨hl,hf⟩ := Finset.mem_filter.mp he
    obtain ⟨hr,hn⟩ := s.good h hl
    rw [hf] at hr hn
    exact ⟨hn,hr⟩
  · rintro ⟨hi,hr⟩
    obtain ⟨ha,hb⟩ := h.roots.mp hr
    apply (s.valid h).roots.mpr
    simpa [move,Route.move,ha,hi] using hb

theorem Step.rep (h : H.Valid) (s : H.Step i j off c) :
    (H.move i j off c).In v ↔ H.In v ∧ v i = c * v j := by
  have he : H.root i = i ∧ H.wt i = 1 := h.roots.mp s.root
  constructor
  · intro hv
    have hi : v i = c * v j := by simpa [move,Route.move,he.1,he.2] using hv i
    refine ⟨fun a => ?_,hi⟩
    by_cases hd : H.root a = i
    · rw [hd,hi]; simpa [move,Route.move,hd,mul_assoc] using hv a
    · simpa [move,Route.move,hd] using hv a
  · rintro ⟨hv,hi⟩ a
    by_cases hd : H.root a = i
    · rw [hv a,hd,hi]; simp [move,Route.move,hd,mul_assoc]
    · simpa [move,Route.move,hd] using hv a
end Flat
end Rank2.Local
