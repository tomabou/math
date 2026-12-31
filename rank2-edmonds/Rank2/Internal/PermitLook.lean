import Rank2.Internal.PermitMulti
import Rank2.Probe.Ask

/-! Paid exclusions for outgoing columns. The extra data wire
contains the full table of weights before the transpose reduction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens
open Matrix Transfer Pencil Reach Run Polynomial Code Internal Large Large.Flow Layout.Seat
variable {m d q h t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {s : Layout m q} {H : Flat q K} {B : Mid m K} {V : Line m → Line m → K}
  {E : Finset (Line m)} {a u : Line m → K} {b₀ : Index m K}
  {z : Fin d → K} {P₀ : ℕ[X]} {D₀ : ℝ} {f₀ : Square.Routine d q 1}

abbrev Exclude (m : ℕ) := Line m → Code (Flat.Weights m) Flag
abbrev Box (m : ℕ) := Both (Flat.Weights m) (Index m)
abbrev View (m q : ℕ) := Both (Flat.Weights q) (Box m)

def screening (s : Layout m q) (C : Route q) (p : Exclude m) :
    Flow (View m q) (View m q) (Option (Line m)) :=
  (Layout.Seat.links s C).bind fun l =>
    Keys.Tree.Permit.batch (tree m) (fun e => .seq (.seq .snd .fst) (p e))
      (fun i : Position s => Square.equiv m (source s i))
      (fun i => Square.equiv m (l.2 i))
      (fun i => .atIdx (.seq .arg .fst) i.val) (.seq (.seq .arg .snd) .snd) l.1

def limitW (q : ℕ) := 17*q+40
def extraW (q e : ℕ) := 2*q*(limitW q+1)*(e+1)

theorem screening_ok (hs : Correct s B a H) (hb : Indexed g h B V b₀)
    (hw : ∀ i, height g (H.wt i) ≤ h) (hu : ∀ i, height g (u i) ≤ h)
    {p : Exclude m} (ht : ∀ e, Internal.Tests g (p e) u (e ∈ E) (limitW q) h) :
    ∃ o, Success B a s.area V E o ∧
      Holds (screening s H.toRoute p) (height g) (H.wt,u,b₀) (H.wt,u,b₀) o
        (findW m q E.card + extraW q E.card) (Keys.Tree.checkH h) := by
  let x := fun i : Position s => Square.equiv m (source s i)
  let y := fun i : Position s => Square.equiv m (partner s H.toRoute i)
  have hscan := Layout.Seat.links_ok (W:=Box m) s (u,b₀) hs.valid hw
  have hh : Low g h (View m q) (H.wt,u,b₀) := ⟨hw,hu,Keys.Tree.Sound.low hb⟩
  have hv := Cost.arg hh
  have hu' := OnlineLocal.built m
  have he : ∀ e, Large.Tests (.seq (.seq .snd .fst) (p e)) (height g)
      (A:=View m q) (H.wt,u,b₀) (e ∈ E) (limitW q) (Keys.Tree.checkH h) := by
    intro e
    obtain ⟨f,hf,hj⟩ := ht e
    have hp : Meets ((.seq .snd .fst : Code (View m q) (Flat.Weights m)).run
        (height g) (H.wt,u,b₀)) u 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨f,hj,(seq_meets hp hf.run).weaken (by omega) (by unfold Keys.Tree.checkH;omega)⟩
  obtain ⟨o,ho,hp⟩ := Keys.Tree.Permit.batch_ok hu'.1 hb x y
    (fun i : Position s => hv.left.get i.val) hv.right.right he (positions s)
  refine ⟨o,?_,(hscan.bind hp).weaken ?_ (by unfold Keys.Tree.checkH;omega)⟩
  · have hr (e : Line m) :
        (∀ j ∈ positions s, outgoingTable B V (x j) e =
          H.wt j.val*outgoingTable B V (y j) e) ↔ Stops B s.area a (V e) := by
      rw [←hs.out,←hs.rules]
      constructor
      · intro hy i
        obtain ⟨r,rfl⟩ := onto s i
        simpa only [x,y,outgoingTable,of_apply,Equiv.symm_apply_apply,
          partner_eq,pin_index,show (pin s r).val = source s r from rfl] using hy r (mem_positions s r)
      · intro hi r _
        simpa only [x,y,outgoingTable,of_apply,Equiv.symm_apply_apply,
          partner_eq,pin_index,show (pin s r).val = source s r from rfl] using hi (pin s r)
    cases o with
    | none =>
      intro e hn
      exact (hr e).mp (ho _ (by rw [hu'.2.1];simp) hn)
    | some e =>
      obtain ⟨_,hn,j,hj,hh'⟩ := ho
      exact ⟨hn,fun h => hh' ((hr e).mpr h j hj)⟩
  · have hcost := Nat.mul_le_mul (length_le s) (Nat.add_le_add_left
      (Nat.mul_le_mul_right (E.card+1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 260 (Nat.succ_le_succ hu'.2.2))
          (limitW q+1))) 2)
    rw [show findW m q E.card + extraW q E.card =
      24*q+2*q*(2+(260*depth m+(limitW q+1))*(E.card+1)) by unfold findW extraW;ring]
    exact Nat.add_le_add_left hcost _

end Rank2.Local.Lens
