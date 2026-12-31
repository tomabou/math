import Rank2.Forest.RebuildOrder
import Rank2.Forest.Component
import Rank2.Online.Address

/-! A charged search of the pivot panel over one candidate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Challenge
open Internal Circuit Code Run
open scoped Classical

variable {m p w h : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq K]
    {B D : Support m} {A : Wire} {g : Gauge K} {x : A K}
    {C : Mid m K} {R : EntryTable m p K} {v u z : Probe p K}
    {r : Bank A (Line m) I} {b : Bank A (Line m) Unit}
    {e : I → Fin p} {q : Reader A (Key m (Channel p) Unit)}

def minorTest (b : Bank A (Line m) Unit) (r : Bank A (Line m) I)
    (i j : Line m) (k : I) :=
  Branch.nz (.sub (.mul (b i ()) (r j k)) (.mul (r i k) (b j ())))

omit [Fintype I] in
theorem minor_flag (hb : Delivers g b x (R*u) 4 h)
    (hr : Delivers g r x (R.submatrix id e) 4 h) (i j : Line m) (k : I) :
    Meets ((minorTest b r i j k).run (height g) x)
      (decide (minor2 (R*u) (actual R (e k)) i j ≠ 0)) 22 (4*h+7) := by
  refine (Branch.nz_meets (((hb i ()).mul (hr j k)).sub
    ((hr i k).mul (hb j ())))).weaken le_rfl ?_
  omega

abbrev Entry (B : Support m) (I : Type) := Members B × Fin 2 × I

def row (t : Entry B I) : Line m := (t.1.val,t.2.1)

abbrev Cell (u n : ℕ) := Fin u × Fin 2 × Fin n

def decode (B : Support m) (e : I → Fin p) (t : Cell (count B) (Fintype.card I)) :
    Entry B I :=
  (⟨Component.points B t.1, Component.mem (Component.points_cover B) t.1⟩,
    t.2.1,Rebuild.schedule e t.2.2)

theorem decode_surjective (B : Support m) (e : I → Fin p) :
    Function.Surjective (decode B e) := by
  rintro ⟨⟨j,hj⟩,l,k⟩
  refine ⟨⟨Component.locate (Component.points_cover B) j hj,l,(Rebuild.schedule e).symm k⟩,?_⟩
  simp [decode]

def sweep {u n : ℕ} (i : Line m) (b : Bank A (Line m) Unit)
    (r : Bank A (Line m) (Fin n)) (v : Fin u → Fin m) : Select A (Option (Cell u n)) :=
  Flow.first (fun t : Cell u n => minorTest b r i (v t.1,t.2.1) t.2.2)
    (Online.ordered Finset.univ)

def scan (B : Support m) (i : Line m) (b : Bank A (Line m) Unit)
    (e : I → Fin p) (r : Bank A (Line m) I) : Select A (Option (Entry B I)) :=
  (sweep i b (Rebuild.arrange e r) (Component.points B)).bind fun t =>
    .label (t.map (decode B e))

def Obtained (B : Support m) (i : Line m) (R : EntryTable m p K) (u : Probe p K)
    (e : I → Fin p) : Option (Entry B I) → Prop
  | none => OnLine B (R*u) (actual R)
  | some t => minor2 (R*u) (actual R (e t.2.2)) i (row t) ≠ 0

theorem scanned (hb : Delivers g b x (R*u) 4 h)
    (hr : Delivers g r x (R.submatrix id e) 4 h)
    (hp : RankPanel B R (R*u) e) (i : Line m) (hi : B i.1 = true)
    (hn : (R*u) i () ≠ 0) :
    Selects g (scan B i b e r) x (Obtained B i R u e)
      (count B*(2*Fintype.card I)*23) (4*h+7) := by
  let L := Cell (count B) (Fintype.card I)
  have ht := Selects.first
    (q := fun t : L => minorTest b r i (row (decode B e t)) (decode B e t).2.2)
    (F := fun t => decide (minor2 (R*u) (actual R (e (decode B e t).2.2)) i
      (row (decode B e t)) ≠ 0))
    (l := Online.ordered Finset.univ) (fun t _ => minor_flag hb hr i _ _)
  simp only [L,Cell,Online.length_ordered,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin] at ht
  unfold scan
  refine (ht.bind (v := 0) (b := 0) ?_).weaken (by omega) (by omega)
  rintro (_|t) he
  · refine Selects.label (show OnLine B (R*u) (actual R) from hp i hi hn ?_)
    rintro ⟨j,l⟩ hj k
    obtain ⟨t,ht⟩ := decode_surjective B e (⟨j,hj⟩,l,k)
    have hh := not_not.mp (of_decide_eq_false (he t (by simp)))
    rw [ht] at hh
    exact hh
  · have hh := of_decide_eq_true he.2
    exact Selects.label hh

end Rank2.Forest.Challenge
