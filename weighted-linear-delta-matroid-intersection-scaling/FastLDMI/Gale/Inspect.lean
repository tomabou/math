import FastLDMI.Gale.Sheet

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


variable [DecidableEq K]

def extract (d : Axis V) (l r : List V) (s : Finset V) (D : Data V K) : Measured (Sheet V K) :=
  let v := Spoke.split d D l r
  let w := sheet d s v.val.1 v.val.2
  ⟨w.result,v.time + w.time + steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.write]⟩

theorem budget {a b i j : ℕ} (e : n ≤ b+1)
    (p : i ≤ 52000*(a+1)*(b+1)) (q : j ≤ 140*(a+1)*(n+1)) :
    i+j+12 ≤ 53000*(a+1)*(b+1) := by
  nlinarith [Nat.mul_le_mul_left (a+1) e]

theorem extract_ok (d : Axis V) (w : SetUp D.hub B s f H l r)
    (a : Pad D.hub B s f D.B D.c) (e : Spoke.Fan D H) :
    let z := extract d l r s D
    Holds D.hub B s f z.result ∧ z.result.count ≤ r.length+1 ∧
    z.time ≤ 53000*(d.len+1)*(r.length+1) := by
  have g : Proper D := ⟨a.base.fix,a.alt⟩
  let v := Spoke.split d D l r
  obtain ⟨u,t,z⟩ := Spoke.split_ok d e w.lists g.facts
  change v.val.1.Closed g.model at u
  have k : Fine D v.val.1 := by
    rcases w.live with b|⟨p,b,i,j,m,y⟩
    · exact ⟨b.fix,fun h m => pin_case u b h m⟩
    exact (bloom u b ⟨i,j,m,(a.exact _).mpr y⟩).1
  obtain ⟨h,c⟩ := sheet_correct u (a.view (Gale.survey u a.calm k)) d
  have q : (ScanView.roots v.val.1).card ≤ r.length+1 := by
    rw [(Spoke.sizes w.lists d).2.1]
    exact size u.valid e
  change Holds _ _ _ _ (sheet d s v.val.1 v.val.2).result ∧
    (sheet d s v.val.1 v.val.2).result.count ≤ _ ∧
    v.time + (sheet d s v.val.1 v.val.2).time + 12 ≤ _
  change v.val.2 = v.val.1.label D at t
  rw [t,c]
  exact ⟨h,q,budget q z (sheet_time _ _ _ _)⟩

def display (d : Axis V) (l r : List V) (s : Finset V) (D : Data V K) : Measured (Sheet V K) :=
  let t := patch d r s D
  let v := extract d l r s t.result
  ⟨v.result,t.time + v.time +
    steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem display_ok (d : Axis V) (w : SetUp D.hub D.B s D.c H l r) :
    let z := display d l r s D
    Holds D.hub D.B s D.c z.result ∧ z.result.count ≤ r.length+1 ∧
    z.time ≤ 54000*(d.len+1)*(r.length+1) := by
  obtain ⟨a,e,k⟩ := patched d w
  obtain ⟨y,j,u⟩ := extract_ok (D := (patch d r s D).result) d w a e
  refine ⟨y,j,?_⟩
  change _ + _ + 11 ≤ _
  nlinarith


end
end FastLDMI.Gale
