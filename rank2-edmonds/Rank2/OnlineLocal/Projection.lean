import Rank2.OnlineLocal.Predict
import Rank2.UniformForest.Saved

/-! Every choice of a projector column is made by two saved header
lookups. No owner, selected-node array or proof field of the logical
forest is reconstructed. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Predict
open Online Forest UniformForest Station
variable {m p : ℕ} {A : Wire}

noncomputable def displayed (A : Wire) (u : Saved m p) (i j : Line m) :
    Code (Both A (Forecast.Rows m)) Scalar :=
  if u.active j.1 then
    match u.projector j.1 with
    | none => Forecast.identity _ m i j
    | some k =>
      .sub (Forecast.identity _ m i j) (.mul
        (.divide (Forecast.identity _ m i k) (.atIdx (.atIdx .snd k.1) k.2))
        (.atIdx (.atIdx .snd j.1) j.2))
  else .lit false

theorem displayed_eq (A : Wire) (u : Saved m p) (i j : Line m) :
    displayed A u i j = Forecast.project u.model.cover (Forecast.identity _ _) .snd i j := by
  unfold displayed Forecast.project
  rw [u.active_eq]
  by_cases h : u.model.forest.active j.1 = true
  · rw [ite_eq_left h,dite_eq_left h,u.projector_eq _ h]
    dsimp only
    by_cases hs : u.model.forest.selected (u.model.cover.owner j.1 h) = true <;> simp [hs]
  rw [ite_eq_right h,dite_eq_right h]

def entry (A : Wire) (u : Saved m p) (i j : Line m) :
    EC (displayed A u i j) 128 2 := by
  unfold displayed
  refine EC.control ?_
  split
  · refine EC.control ?_
    split <;> emit_ec
  exact (EC.lit false).pad

def dense (A : Wire) (u : Saved m p) :
    EC (Forecast.dense A u.model.cover) 128 4 := by
  unfold Forecast.dense Code.matrix
  refine EC.tab (a:=4) (fun i => EC.tab (a:=2) (fun j =>
    (entry A u i j).relabel (displayed_eq A u i j)) ?_) ?_
  all_goals rw [show Listing.fee (Line m)=3 from rfl];decide

def multiply (m p : ℕ) : EC (Station.multiply m p) 128 4 := by emit_ec
def core (m p : ℕ) (i j : Line m) : EC (Station.core m p i j) 128 0 := by emit_ec
def image (m p : ℕ) (i : Line m) (j : Unit) : EC (Station.image m p i j) 128 0 := by emit_ec

def project (u : Saved m p) : EC (Station.project u.model) 128 (2*price m+30) := by
  let a := create u.parent (core m p) (image m p) (by decide)
  let y := (multiply m p).keep (a.keep (dense (ProjectData m p) u))
  exact (y.pad (b:=2*price m+30) (by omega)).relabel
    (by rw [show u.parent = u.model.cover.parent from funext u.parent_eq];rfl)

end Rank2.OnlineLocal.Predict
