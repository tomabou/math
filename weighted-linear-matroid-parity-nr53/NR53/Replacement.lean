import NR53.Switch
import NR53.LabelCode

/-! Array implementation of the exchange schedule, including both
inverse maps. Each map uses only indexed scalar writes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Elim
variable {F : Type} [Field F] {r p b : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r}
  {a a' : Roster} {o : Order J S a} {q : Order K T a'}
namespace Swap
variable {x : Input F} {u v : Answer}
  {h : Order (pairsAt x u) (unitsAt x u) a}
  {j : Order (pairsAt x v) (unitsAt x v) a'}
  (g : Switch h j b)

def insertions (p : ℕ) (a' : Roster) (d : Ids) :=
  tab 0 d.1 (fun k => basisId p a' (d.2 k))

def replace (p : ℕ) (a : Roster) (v : Answer) (e inv : Mem ℕ) (i : ℕ) :=
  if removes p a v i then e (inv i) else basisId p a i

def addresses (r p : ℕ) (a a' : Roster) (u v : Answer) :=
  let d := difference r p a v
  let e := insertions p a' (difference r p a' u)
  (d,e,Refine.last (replace p a v e (Refine.last d.2 d.1)) r)

theorem inverse_id {l : Mem ℕ} {f : Fin b → Fin r}
    (w : Chart.Points l f) (i : Function.Injective f) (k : Fin b) :
    Refine.last l b (f k).val = k.val := by
  rw [← w]
  obtain ⟨y,z⟩ := Refine.last_mem l k.isLt
  let j := (⟨_,y⟩ : Fin b)
  have t : f j = f k := Fin.ext ((w j).symm.trans (z.trans (w k)))
  exact congrArg Fin.val (i t)

omit [Field F] in
theorem entering {d : Ids} (l : d.1 = b) (c : Chart.Points d.2 g.put) (k : Fin b) :
    insertions x.pairs a' d k.val = axisId (g.entered k) := by
  rw [insertions,l,tab_in _ _ k.isLt,c,j.basisId_eq];rfl

omit [Field F] in
theorem replaces {d d' : Ids} (l : d.1 = b) (e : Chart.Points d.2 g.remove)
    (m : d'.1 = b) (c : Chart.Points d'.2 g.put) (i : Fin x.rows) :
    replace x.pairs a v (insertions x.pairs a' d') (Refine.last d.2 d.1) i.val =
      axisId (g.destination i) := by
  have w (i : Fin x.rows) : removes x.pairs a v i.val = true ↔
      i ∈ missing h (pairsAt x v) (unitsAt x v) := by
    simp only [removes, Bool.not_eq_true',← Bool.not_eq_true,h.basisId_eq,
      contains_iff,missing_iff]
  by_cases z : i ∈ missing h (pairsAt x v) (unitsAt x v)
  · obtain ⟨k,rfl⟩ := (g.left.range i).mp z
    rw [replace,ite_eq_left ((w _).mpr z),l,inverse_id e g.left.inj,g.enters,entering g m c]
  · rw [replace,ite_eq_right (mt (w _).mp z),h.basisId_eq,g.stays i z]

omit [Field F] in
theorem backwards {d d' : Ids} (l : d.1 = b) (e : Chart.Points d.2 g.remove)
    (m : d'.1 = b) (c : Chart.Points d'.2 g.put)
    {f : Equiv.Perm (Fin x.rows)} (y : ∀ i, g.destination (f i) = old j.basisOrder i)
    (i : Fin x.rows) :
    Refine.last (replace x.pairs a v (insertions x.pairs a' d') (Refine.last d.2 d.1))
      x.rows (basisId x.pairs a' i.val) = (f i).val := by
  have z := replaces g l e m c
  rw [j.basisId_eq,← y,← z]
  obtain ⟨r,t⟩ := Refine.last_mem (replace x.pairs a v (insertions x.pairs a' d') (Refine.last d.2 d.1)) (f i).isLt
  exact congrArg Fin.val (g.destination_inj (axisId_inj
    ((z ⟨_,r⟩).symm.trans (t.trans (z (f i))))))
end Swap
end NR53.Ordinary
