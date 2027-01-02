import NR15.Tier.JbFrame
import NR15.Tier.JcAccess
import NR15.Tier.JdProbe
import NR15.Tier.JxBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset Recovery Rack Recovery.Book
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : Board} {g : Grid F} {u : Register F} {t : ℕ}

open Mid Book.Double
abbrev Launch (F : Type) := ℕ × Grid F × Board × Register F
abbrev Choice := Bool × Mem Bool × Mem Bool


namespace Launch
variable (a : Launch F) (p : Solver F)
def table := a.2.2.1
def reply : Bool × Ordinary.Answer := a.table.go a.2.1
def job := a.table.sent a.2.1 a.2.2.2 a.1 a.reply.2
def answer : Choice :=
  if a.reply.1 then
    (true,a.table.chosenUnits a.job,(p.run a.job).1.2.2)
  else (false,fun _ => false,fun _ => false)

def total (a : Launch F) (p : Solver F) :=
  (Substitute.Pool.chosen a.2.2.2.1.2 (a.answer p).2.2).card

theorem pay_read (x : I → Board) (u : I → Argument F)
    (b : Budget T) (m : ∀ i, ((x i).n:ℝ) ≤ T i) :
    Paid F (fun i => (x i,u i)) (fun i => (x i).chosenUnits (u i)) T := by
  have z := Fixed.var (F:=F) (X:=Board × Argument F)
  have v := Fixed.var (F:=F) (X:=(Board × Argument F) × ℕ)
  have d := (v.fst.fst.fst.snd.get v.snd).snd
  exact z.fst.fst.fst.fst.payTab (.bit false)
    (((d.fst.neg.both (fixed_at v.fst.fst v.snd).neg).both d.snd).both
      (((fixed_sheet v.fst.snd).snd.get v.snd).fst.fst)) _ b m

theorem paid (q : I → Launch F) (p : Solver F)
    (b : Budget T) (m : ∀ i, ((q i).table.n:ℝ)+1 ≤ T i)
    (h : ∀ i, Ordinary.HI.runTime ((q i).table.bloom (q i).2.1).baseInput ≤ T i)
    (u : ℕ) (c : ∀ i, (q i).reply.1 = true → ((p.run (q i).job).2:ℝ) ≤ u * T i) :
    Paid F q (fun i => (q i).answer p) T := by
  have g (i : I) : ((q i).table.n:ℝ) ≤ T i := (le_add_of_nonneg_right zero_le_one).trans (m i)
  have y := Paid.input (F:=F) (a:=q) (T:=T)
  have r := (y.snd.fst.pair y.snd.snd.fst).seq (pay_go _ _ b g h)
  have d := pay_packet_lit (fun i => (q i).table) (fun i => (q i).2.1)
    (fun i => (q i).2.2.2) b g (fun i => (q i).1)
  have j : Paid F q (fun i => (q i).job) T :=
    (d.pair r.snd).seq ((paid_feed (F:=F)).pull _ |>.mono fun i => by
      change (Book.size ((q i).table.packet_lit _ _ _):ℝ)+1 ≤ _
      rw [Board.size_at_lit]
      exact m i)
  change Paid F q (fun i => if (q i).reply.1 then _
    else (false,fun _ => false,fun _ => false)) T
  refine Paid.choose b r.fst ?_ ?_
  · let J := {i // (q i).reply.1 = true}
    have v : Paid F (fun i : J => (q i).job) (fun i => (p.run (q i).job).1)
        (fun i => T i) := ⟨p,u,fun i => ⟨rfl,c i i.property⟩⟩
    have t := (y.snd.snd.fst.pair j).seq (pay_read _ _ b g)
    have l := (Fixed.bit (F:=F) (X:=Launch F) true).paid q b
    exact (l.pull (Subtype.val : J → I)).pair ((t.pull Subtype.val).pair
      ((j.pull Subtype.val).seq v.snd.snd))
  have e := Fixed.bit (F:=F) (X:=Launch F) false
  exact (e.pair (e.empty.pair e.empty)).paid _ (fun i => b i)

end Launch
end NR53.Packing
