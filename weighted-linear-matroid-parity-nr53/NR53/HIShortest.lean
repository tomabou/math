import NR53.GrowCell
import NR53.InspectCell
import NR53.LoadFee

/-! There is one pair of compiled cells for the entire field. In
particular it does not depend on the rank or the choice of a basis. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary

section
open Cursor
variable {F : Type} [Field F] [DecidableEq F]

theorem Sample.bound {w : Sample F} {z : w.Out} {v : Desk (Frame F)} {C : ℕ}
    (q : w.Yields z v) {a : Desk (Frame F) × ℕ} (h : a.1 = v)
    (b : (a.2:ℝ) ≤ C*w.bill z) :
    w.view.OK w.s z (C*8) (fun _ => 1) a := by
  refine ⟨h.symm ▸ q.1,q.2,?_⟩
  unfold Sample.bill at b
  rw [← mul_assoc] at b
  exact_mod_cast b

theorem engine (F : Type) [Field F] [DecidableEq F] :
    ∃ b : Cells F (ExtraData (Frame F)),
      ∀ {p r N : ℕ} {J : Selection p} {S : Selection r} (M : Three.Data J S F),
      2*p ≤ N → 2*J.card+S.card = r →
      Controls b (task F J S N) (cfg J S N).model (workset M N) r (r/2) := by
  obtain ⟨g,C,pay⟩ := GCase.paid (F := F)
  obtain ⟨d,D,cost⟩ := ICase.paid (F := F)
  refine ⟨⟨⟨g,C*8⟩,⟨d,D*8⟩⟩,?_⟩
  intro p r N J S M cap sz
  refine ⟨(frameView F J S N).controls_base M cap sz,?_,?_⟩
  · intro s k i j _ row col h y e
    let w : GCase F := ⟨⟨p,r,N,J,S,M,cap,sz,s,h.good,y,e⟩,k,i,j,row,col,h⟩
    exact Sample.bound (a := g.run w.raw) (C := C) w.correct (pay w).1 (pay w).2
  · intro s k a i j kn ah row col h y e
    let w : ICase F := ⟨⟨p,r,N,J,S,M,cap,sz,s,h.good,y,e⟩,k,a,i,j,kn,ah,row,col,h⟩
    exact Sample.bound (a := d.run w.raw) (C := D) w.correct (cost w).1 (cost w).2

end

/-! A shortest improving exchange, including recognizing that none
exists, in O((r+1)(r+2p+1) log(r+2p+2)) from the current chart. -/
section
open Cursor Route
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {T : I → ℝ}

def viewer (x : Ordinary.State F) : Display (Frame F) x :=
  frameView F (x.1.decode x.2.1) (singles x) (room x.1)

theorem charge_bound (x : Ordinary.State F) (v : Valid x) :
    total x (viewer x) ≤ 15*prepTime x.1 := by
  let r := x.1.rows
  let p := x.1.pairs
  let N := room x.1
  let d := depth p r N
  let J := x.1.decode x.2.1
  let S := singles x
  let t := (full (initial x) N (r/2)).state
  have h : spent r (span p r N) (cfg J S N) t ≤
      (r+1)*span p r N + (span p r N+1)*r :=
    final_spent (initial x) (Nat.le_add_right _ _) v.2 _
  have k : span p r N = 3*(r+2*p)+2 := by
    change 2*p+r+2*(2*p+r+1) = _
    ring
  change d*(9*r*(r+2*p)) + d*spent r (span p r N) (cfg J S N) t ≤
    15*((r+1)*(r+2*p+1)*d)
  rw [← mul_add,show 15*((r+1)*(r+2*p+1)*d) = d*(15*((r+1)*(r+2*p+1))) by ring]
  apply Nat.mul_le_mul_left
  refine le_trans (Nat.add_le_add_left h _) ?_
  rw [k]
  nlinarith

theorem paid_first (x : I → Ordinary.State F) (h : ∀ i, Valid (x i))
    (r : ∀ i, 0 < (x i).1.rows) :
    Paid F (fun i => Route.entry (x i)) (fun i => (first F).run (x i))
      (fun i => runTime (x i).1) := by
  obtain ⟨b,c⟩ := engine F
  have k := load_bound x
  refine from_cells (b := b) x (fun i => viewer (x i)) (fun i => loadDesk (x i)) h r
    (fun i => c (initial (x i)) (Nat.le_add_right _ _) (h i).2) (fun i => loaded (h i))
    k.budget k.rows k.pairs (paid_load x) 15 ?_
  intro i
  change (total _ _:ℝ) ≤ ((15:ℕ):ℝ)*(prepTime (x i).1:ℝ)
  exact_mod_cast charge_bound (x i) (h i)

end

end NR53.Ordinary.HI
