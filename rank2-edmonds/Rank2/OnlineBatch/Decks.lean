import Rank2.OnlineBatch.Atlas
import Rank2.OnlineBatch.PairRows
import Rank2.Large.PatchOps

/-! Sparse decks, with direct access to the local index table or the
group dictionary. Membership tests disappear from the lifted deck
because every row handed to the probe belongs to its slot list. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large
variable {m c : ℕ} {I : Type} {G : Finset (Fin m)}

structure Districts (X : Type) [Fintype X] where
  active : Finset X
  group : Reader X (Finset X)

def Districts.logical {X : Type} [Fintype X] (p : Districts X) : Zones X :=
  ⟨p.active,p.group.view⟩

def Districts.beginAt (S : Finset (Fin m)) : Districts (Fin m) :=
  ⟨S,⟨fun i => .step {i} 8,fun _ => by simp only [Run.step,limit];omega,fun _ => rfl⟩⟩

@[macro_inline] def Panel.groupCols (p : Districts (Fin m)) (f : I → Line m)
    (hc : 4 ≤ c := by decide) :
    Panel (columnView p.logical f) c 0 1 (limit m) where
  load u := chain (p.group.read (f u).1) rows
  value u := rows_eq _
  peak u := by simp only [chain,Reader.peak,rows_peak,Nat.max_zero]
  work u := by
    have h := p.group.work (f u).1
    rw [Fintype.card_fin] at h
    have t := rows_work (p.group.read (f u).1).val
    change (p.group.read (f u).1).work+_+16 ≤
      listCost 1 (coords (p.group.read (f u).1).val).card+_
    omega
  entry u i _ := by
    change EC (Code.get .arg (f u) i) c 0
    emit_ec

@[macro_inline] def Panel.lifted (t : Atlas G) (I : Type) [Fintype I]
    (hc : 4 ≤ c := by decide) :
    Panel (liftedView t.logical I) c (limit m+1) 1 0 where
  load _ := rows G
  value _ := rows_eq G
  peak _ := rows_peak G
  work _ := (Nat.le_add_right _ 32).trans (rows_work G)
  entry u i hi := by
    have h := (in_coords G i).mp hi
    simp only [liftedView,dite_eq_left h]
    let e := EC.pull (p:=fun j : Fin G.card =>
      (Code.get .arg (j,i.2) u : Code (Mat (Line G.card) I) Scalar))
      (v:=id) (a:=0) (c:=c) t.position ⟨i.1,h⟩ (fun j => by emit_ec)
    have hm : Fintype.card G ≤ m := by simpa using G.card_le_univ
    exact e.mono le_rfl (Nat.add_le_add_right (limit_mono hm) 1)

end Rank2.Online.Batch
