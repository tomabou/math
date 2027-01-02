import NR15.Flag.StaticAction
import NR15.Flag.StaticCharge

/-! Numerical program for a variable time action: filter the
persistent targets, evaluate a compact panel, scatter the result. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {a : ι → Action F} {R : ι → ℕ}

def ticket (δ : ℝ) (a : Action F) (r : ℕ) := cost δ a.1.1 r a.1.2.1 a.1.2.2

theorem paid_request (e : 0 < δ) (u : ∀ i, Permit (a i).1.1 (R i))
    (d : ∀ i, 0 < (a i).1.2.1)
    (g : ∀ i, (a i).1.2.1 * (a i).1.2.2 + (a i).1.2.1 ≤ depth (a i).1.1) :
    Paid F a (request ∘ a) (fun i => ticket δ (a i) (R i)) := by
  let T := fun i => ticket δ (a i) (R i)
  have t : Budget T := fun i => floor (d i) ..
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have h := (show Fixed F (fun x : Action F => menu x.1) by circuit).paid a t
  have b : Paid F a (fun i => targets (a i).1) T :=
    h.seq (paid_pick t (fun i => (scan_pick (u i) (d i) (g i)).trans (include_scan ..)))
  have q : Paid F a (fun i => input (a i).1) T :=
    (p.fst.pair b).seq ((paid_panel _).mono (fun i =>
      (scan_panel (u i) (d i) (g i)).trans (include_scan ..)))
  have l := q.seq ((Loom.paid_run e _).mono (fun i => charge (u i) (d i) (g i) e))
  exact (b.pair p.fst.fst.snd.fst).pair (p.snd.fst.pair (p.snd.snd.pair l))

theorem billed (e : 0 < δ) (u : ∀ i, Permit (a i).1.1 (R i))
    (d : ∀ i, 0 < (a i).1.2.1)
    (g : ∀ i, (a i).1.2.1 * (a i).1.2.2 + (a i).1.2.1 ≤ depth (a i).1.1) :
    Paid F a (perform ∘ a) (fun i => ticket δ (a i) (R i)) := by
  let T := fun i => ticket δ (a i) (R i)
  have t : Budget T := fun i => floor (d i) ..
  have p := paid_request e u d g
  have h := p.thenFixed ((Fixed.num 0).lt Fixed.var.fst.fst.fst) t
  apply Paid.test (p:=fun i => 0 < (targets (a i).1).1) t h
  · let J := {i // 0 < (targets (a i).1).1}
    exact ((p.pull (Subtype.val : J → ι)).seq (Replay.Change.paid_apply
      (fun i => t _) (fun i => i.property) (fun i => area (u i) (d i) (g i) e))).congr
      (fun i => (ite_eq_left i.property).symm)
  exact Paid.input.snd.snd.congr (fun i => (ite_eq_right i.property).symm)

end NR15.Flag.Static
