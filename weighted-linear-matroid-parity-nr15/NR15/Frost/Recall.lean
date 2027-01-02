import NR15.Frost.Update

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

set_option quotPrecheck false
local notation "mˣ" => Front.climb z
local notation "x₀" => ((Front.climb z,d₀,v) : RowBook F)
local notation "b₀" => (Repair.printed z).1.2
local notation "ρ₀" => (fun i : Fin n => d₀ i.val)

def recover (x : RowBook F) (i j : ℕ) :=
  if frozen x i then
    if pos x i = pos x j then
      if (Pile.top (x.1.2 i).2).2.1 = (Pile.top (x.1.2 j).2).2.1 then 0 else x.2.2 i j
    else 0
  else fromInside x.1.1.1.1.1 x.1.2 i j

def retrieve (x : RowBook F) (i j : ℕ) :=
  undoAt x.1.1.1.1.1 x.1.2 i j - fromInside x.1.1.1.1.1 x.1.2 i j + recover x i j

def renewed (x : RowBook F) : RowBook F := (x.1,x.2.1,(renew x).2)

theorem frozen_eq (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (i j : Fin n) (q : i.val < b₀) (r : frozen x₀ i.val = true) :
    recover (renewed x₀) i.val j.val = fromInside mˣ.1.1.1.1 mˣ.2 i.val j.val := by
  have a := (opened (d₀:=d₀) (v:=v) w i).mp r
  have l : ((Front.climb z).2 i.val).1 = true := (w.flags _).mpr a.1
  have s (k : Fin n) : pos (renewed x₀) k.val = ((crest w).pin k).val := w.mid.data.hub k
  rw [recover,ite_eq_left (show frozen (renewed x₀) i.val = true from r),s,s,
    fromInside,ite_eq_left l,w.mid.data.hub,w.mid.data.hub]
  change (if ((crest w).pin i).val = ((crest w).pin j).val then
      (if (Pile.top ((Front.climb z).2 i.val).2).2.1 = (Pile.top ((Front.climb z).2 j.val).2).2.1
      then 0 else (renew x₀).2 i.val j.val) else 0) = if ((crest w).pin i).val =
      ((crest w).pin j).val then _ else 0
  rw [w.pushed,w.pushed]
  split
  next h =>
    have r := descent w
    have k := (Fin.ext h : (crest w).pin i = (crest w).pin j)
    have l₁ := (r.up _ a.1).head
    have l₂ := (r.up _ ((r.fixed i j k).mp a.1)).head
    have g := exposed r e (operate w e) a.1 a.2 k.symm q
    change (if (Pile.top ((crest w).pole i)).2.1 = (Pile.top ((crest w).pole j)).2.1 then
      0 else (renew x₀).2 i.val j.val) = _
    refine Eq.trans ?_ g.symm
    refine if_congr ?_ rfl rfl
    rw [link,link,l₁,l₂,tag_fin,tag_fin,Fin.val_inj]
  rfl


end NR15.Frost
