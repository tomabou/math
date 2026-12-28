import GMP.Panels.Passes

/-!
# The filtering pass and its account

Timing.Present is independent of both the pending set and the
numerical directory. The same timing may therefore be used after
retiring colors and closing owners.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

variable {S : Type} {n h : ℕ} {q : Directory S}
  {b c : Book} {a : Buffer} {j : Log} {t : Timing}
  {C : Catalog q n} {u : Front (Fin n)} {s : Desk S} {z : Positions (Fin n)}
  {F : Cuts.Forest} {G : Cuts.Scheme F} {f : Cuts.Map n}
  {D D' : Cuts.Dates} {U : Finset ℕ}

structure Timing.Present (G : Cuts.Scheme F) (f : Cuts.Map n) (D : Cuts.Dates)
    (U : Finset ℕ) (t : Timing) : Prop where
  layout : t.1.2.1 = F.records
  linked : Cuts.Bound F t.2.1 U
  named : Cuts.Named t.2.2 f
  packed : Cuts.Scheduled G D t.1.1 t.1.2.2
  live : Cuts.Due G D t.2.1

def Timing.agenda (t : Timing) (b : Book) (s : Desk S) : Cuts.Agenda S :=
  (t.1,t.2.1,t.2.2,b,s)

def Timing.ofAgenda (r : Cuts.Agenda S) : Timing := (r.1,r.2.1,r.2.2.1)

def relay (G : Cuts.Scheme F) (D : Cuts.Dates) (U : Finset ℕ) :=
  Cuts.banked G D + 44*U.card

theorem Timing.Present.state (ok : Timing.Present G f D U t) (fit : Fits C u s)
    (loc : Located C b) : Cuts.StateOK C G f D (U,u) (t.agenda b s) :=
  ⟨ok.layout,⟨ok.linked,ok.named,loc,fit⟩,ok.packed,ok.live⟩

theorem Timing.from_state {r : Cuts.Agenda S} {m : Cuts.Mark n}
    (ok : Cuts.StateOK C G f D m r) : Present G f D m.1 (ofAgenda r) :=
  ⟨ok.layout,ok.ready.linked,ok.ready.named,ok.packed,ok.live⟩

def Log.tally (j : Log) : Cuts.Tally := ((j.1.1.1,j.1.2),j.2.2)

theorem refreshStack_spec (ok : Timing.Present G f D U t) (fit : Fits C u s)
    (loc : Located C b) (read : Holds a z h)
    (plan : Cuts.ScheduleOK G j.tally b D (sequenceOf z h) D') :
    ∃ V t' w c s' paid, refreshStack q (inputs h a j t b s) = (inputs h a j t' c s',paid) ∧
      Timing.Present G f D' V t' ∧ Fits C w s' ∧
      Restricted u w b c (Cuts.lost f t.2.1 t'.2.1) ∧
      paid + relay G D' V + fund C w s' ≤
        relay G D U + fund C u s + 136*(h+1) + 5 := by
  let r := Cuts.refresh q (h,a,j.tally,t.agenda b s)
  let last := r.1.2.2
  obtain ⟨⟨ha,ht⟩,m,now,eff,pay⟩ := Cuts.refresh_spec (ok.state fit loc) read plan
  refine ⟨m.1,Timing.ofAgenda last,m.2,last.2.2.2.1,last.2.2.2.2,r.2,?_,
    Timing.from_state now,now.ready.registry,eff.removed,?_⟩
  · simp only [inputs,refreshStack,frame,Timing.ofAgenda,last,r,Timing.agenda,Log.tally]
      at ha ht ⊢
    simp only [ha,ht,Prod.mk.eta]
  · simp only [relay,Cuts.escrow,Cuts.bank,Timing.agenda,last,r] at pay ⊢
    omega

end GMP.Panels.Commit
