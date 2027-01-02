import NR15.Tier.GbLayout
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}


structure Fold (u : Supply F) (t : ℕ) (L : Set (Fin n)) (a : Fin n) : Prop where
  live : a ∈ L
  pin : pivot u t = a.val
  area : ∀ i : Fin n, active u t i.val = true ↔ i ∈ L

namespace Fold
variable (m : Fold u t L a) (h : Plan n u)
include m h

theorem hit {i : Fin n} (v : i ∈ L) : mark u (t+1) i = a.val :=
  (h.next i).trans ((ite_eq_left ((m.area i).mpr v)).trans m.pin)

theorem skipped {i : Fin n} (v : i ∉ L) : mark u (t+1) i = mark u t i :=
  (h.next i).trans (ite_eq_right fun e => v ((m.area i).mp e))

theorem area_next (q : Layout u t part) (c : Whole u t L) :
    cell u (t+1) a = L := by
  ext i
  refine ⟨fun e => ?_,fun y => m.hit h y⟩
  by_contra v
  have r : mark u t i = a.val := (m.skipped h v).symm.trans e
  have y := (c.fiber q i).mp
  rw [show part.pin i = a from Fin.ext ((q.labels _).symm.trans r)] at y
  exact v (y m.live)

theorem whole (q : Layout u t part) (c : Whole u t L) : Whole u (t+1) L := by
  intro i y j e
  rw [←m.area_next h q c]
  exact e.symm.trans (m.hit h y)

theorem lone : leaders u (t+1) L = {a} := by
  ext i
  constructor
  · intro e
    exact Fin.ext (e.2.symm.trans (m.hit h e.1))
  · rintro (rfl : i = a)
    exact ⟨m.live,m.hit h m.live⟩

theorem fare {f : Fin n → ℤ} {l : ℤ} (d : ∀ i ∈ L, payline u t i = f i)
    (v : time u t = l) : ∀ i ∈ L, payline u (t+1) i = stretch f a l i := by
  intro i e
  have g : i.val < u.1.1 := by rw [h.width];exact i.isLt
  simp only [payline,run_next,put,prices,tab_in _ _ g,ite_eq_left ((m.area i).mpr e),
    m.pin,v,Fin.val_inj,stretch]
  change (if a = i then payline u t i + l else payline u t i - l) = _
  rw [d i e]

omit h in
theorem pointer : slot u (t+1) a = (true,t,0) := by
  simp only [slot,run_next,put,m.pin,store_same]

theorem layout (q : Layout u t part) (c : Whole u t L)
    (small : binary (color u) L) (other : ∃ k ∈ L, k ≠ a) :
    ∃ e : Rescan.Period.Partition n, Layout u (t+1) e := by
  let f := fun i => if i ∈ L then a else part.pin i
  have fix (i) : f (f i) = f i := by
    by_cases d : i ∈ L
    · simp [f,d,m.live]
    · have b : part.pin i ∉ L := fun e => d ((c.fiber q i).mp e)
      simp [f,d,b,part.fixed]
  have prev (i) (e : i ∉ L) : {j | f j = i} = part.area i := by
    ext j
    change f j = i ↔ part.pin j = i
    by_cases z : j ∈ L
    · have b := (c.fiber q j).mpr z
      have ne : a ≠ i := fun h => e (h ▸ m.live)
      have ne' : part.pin j ≠ i := fun h => e (h ▸ b)
      simp [f,z,ne,ne']
    · simp [f,z]
  have second (i) (e : f i = i) : ∃ j, f j = i ∧ j ≠ i := by
    by_cases y : i ∈ L
    · have eq : a = i := (ite_eq_left y).symm.trans e
      obtain ⟨k,d,v⟩ := other
      exact ⟨k,(ite_eq_left d).trans eq,eq ▸ v⟩
    · obtain ⟨j,s,z⟩ := part.second i ((ite_eq_right y).symm.trans e)
      exact ⟨j,show j ∈ {j | f j = i} from by rw [prev i y];exact s,z⟩
  let w : Rescan.Period.Partition n := ⟨f,fix,second⟩
  have read (i : Fin n) : mark u (t+1) i = (w.pin i).val := by
    by_cases z : i ∈ L
    · exact (m.hit h z).trans (congrArg Fin.val (show f i = a from ite_eq_left z).symm)
    · exact (m.skipped h z).trans ((q.labels _).trans
        (congrArg Fin.val (show f i = part.pin i from ite_eq_right z).symm))
  refine ⟨w,read,?_⟩
  intro i d
  by_cases e : i ∈ L
  · have z : a = i := (ite_eq_left e).symm.trans d
    have l : w.area i = cell u (t+1) i := by
      ext j
      simp [cell,Rescan.Period.Partition.area,read,Fin.val_inj]
    rw [l,←z,m.area_next h q c]
    exact small
  · change binary (color u) {j | f j = i}
    rw [prev i e]
    exact q.slender _ ((ite_eq_right e).symm.trans d)

end Fold
end NR53.Recovery.Mid.Fir

