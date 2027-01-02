import NR15.Flag.MachineForward
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace DeskPay
open Parameters
open Ordered.Pale
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → Labels}
    (g : ∀ i, Fund c (P i) (T i))
    (v : ∀ i, Point c (P i) (D i) (G i))
theorem parse (D : I → Market.Desk F) (G : I → Grid F) (b : Budget T) (P : I → Size) :
    Paid F (fun i => data (P i) (D i) (G i)) (fun i => rawIn (P i) (D i)) T := by
  have h := (Fixed.var (F:=F)).paid (fun i => data (P i) (D i) (G i)) b
  exact h.fst.pair (h.snd.fst.fst.fst.pair h.snd.fst.snd)

variable (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
include g v
theorem open_entry {u : ∀ i, Archive ok pos c (P i) (D i)}
    (a : ∀ i, (u i).newly (G i)) :
    Paid F (fun i => rawIn (P i) (D i))
      (fun i => entry (u i).x (noneAt F) (leaves (total (P i))) Flock.clear 0 (vacant F)) T := by
  let q := fun i => rawIn (P i) (D i)
  have b := budget g
  have h := (Fixed.var (F:=F)).paid q b
  have z := ((Fixed.num (F:=F) 0).empty).paid q b
  have r := (z.pair z).pair (z.pair (z.pair (still.paid q b)))
  have l := (pay_stamps g v).congr (fun i => (a i).2.1.symm)
  have t := (show Fixed F (fun _ : RawIn F => (Flock.clear,fun _ : ℕ => (0:ℕ))) by circuit).paid q b
  have p := (Fixed.lit (F:=F) 0).empty.empty.paid q b
  have m := (Fixed.num (F:=F) 0).paid q b
  exact (h.pair l).pair (r.pair ((h.fst.seq (pay_leaves g)).pair
    (t.fst.pair (t.snd.pair ((m.pair m).pair (p.pair (p.pair p)))))))

omit g
theorem start (m : Cover δ c k) :
    Paid F (fun i => data (P i) (D i) (G i))
      (fun i => Machine.start ok pos c (P i) (D i) (G i)) (fun i => reserve δ k (P i)) := by
  let W := fun i => reserve δ k (P i)
  have b : ∀ i, Fund c (P i) (W i) := fun i =>
    ⟨(v i).toSized,(Parameters.extra (v i).toSized m).trans ((v i).toSized.budget pos.le k)⟩
  choose u a y using fun i => Machine.opened ok pos (v i)
  have q := open_entry b v ok pos a
  have l := q.seq (pay_forward b (fun i => (u i).x) ok pos
    (fun i => begins ((u i).x.scene ok pos)))
  have w := l.seq (((Sweep.paid_fly false (Sweep.paid_advance J pos)).paid
    (fun i => (a i).2.2)).mono
    (fun i => Parameters.start (v i).toSized m _ (u i).limited))
  exact (parse D G (budget b) P).seq
    ((q.fst.snd.pair w).congr y)

end DeskPay
end NR15.Flag.Aux.Epoch
